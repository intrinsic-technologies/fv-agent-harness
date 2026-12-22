import Harness.Proofs.ServiceElfUlib
import Harness.Proofs.ServiceElfOpsHistory

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)

def Writable (x : Word) (n : Nat) :=
  (0x100166694 ≤ x.toNat ∧ x.toNat + n ≤ 0x1008a7744) ∨
  (0x103ef1000 ≤ x.toNat ∧ x.toNat + n ≤ 0x103ff0000)

def Readable (x : Word) (n : Nat) :=
  Writable x n ∨
  (0x100027000 ≤ x.toNat ∧ x.toNat + n ≤ 0x10002d498) ∨
  (0x10002e040 ≤ x.toNat ∧ x.toNat + n ≤ 0x10002e078) ∨
  (0x100de7db0 ≤ x.toNat ∧ x.toNat + n ≤ 0x1013e7db0)

def Sensitive (j : Nat) :=
  (0x103ef0000 ≤ j ∧ j < 0x103ef1000) ∨ (0x100de79a4 ≤ j ∧ j < 0x100de7db0)

def Span (x : Word) (n j : Nat) := x.toNat ≤ j ∧ j < x.toNat + n

theorem addr (x : Word) (i : Nat) (ok : x.toNat + i < 2^64) :
    (bump x i).toNat = x.toNat + i := by
  rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

theorem Readable.part {x : Word} {n : Nat} (h : Readable x n) {i k : Nat}
    (ok : i + k ≤ n) : Readable (bump x i) k := by
  unfold Readable Writable at *
  rw [addr _ _ (by omega)]; omega

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}

structure Layout (m : σ) : Prop where
  text : ∀ t : X86.State σ, t.external = m → Mapped image t
  input : ∀ t : X86.State σ, t.external = m → ∀ x n, Readable x n → DataReadable t x n
  output : ∀ t : X86.State σ, t.external = m → ∀ x n, Writable x n → DataWritable t x n
  rmw : ∀ x n, Writable x n → DataModel.Accessible .Memory_Read_Modify_Write m x n

structure Delta (m m' : σ) (P : Nat → Prop) : Prop where
  keep : ∀ x : Word, ¬ P x.toNat → PhysicalMemory.read m' x = PhysicalMemory.read m x
  live : Layout m → Layout m'
  rights : ∀ {ty a n}, DataModel.Accessible ty m a n → DataModel.Accessible ty m' a n

theorem Layout.read (h : Layout t.external) (ok : Readable x n) : DataReadable t x n :=
  h.input t rfl _ _ ok

theorem Layout.write (h : Layout t.external) (ok : Writable x n) : DataWritable t x n :=
  h.output t rfl _ _ ok

theorem Layout.code (h : Layout t.external) (pin : c.found image) : CodeIn c.code t :=
  ServiceElf.slice_code (h.text t rfl) pin

theorem Layout.source (h : Layout t.external) (data : Resident t.external x bs)
    (ok : Readable x bs.length) : ByteSource t x bs :=
  ⟨fun _ lt => h.read (ok.part lt),data⟩

theorem Layout.self (h : Layout m) (s : X86.State σ) (v : BitVec n)
    (ok : Writable x (n/8)) (whole : n % 8 = 0) (lim : n ≤ 128) :
    memLoad (memStore m x v) x n = v := by
  have w := h.output { s with external := m } rfl _ _ ok
  exact memLoad_memStore_of_accessible _ _ whole lim _ w.mem w.low

theorem Delta.refl : Delta m m P := ⟨fun _ _ => rfl,id,fun v => v⟩

theorem Delta.widen (h : Delta m m' P) (incl : ∀ j, P j → Q j) : Delta m m' Q :=
  ⟨fun _ no => h.keep _ (no ∘ incl _),h.live,fun v => h.rights v⟩

theorem Delta.trans (h : Delta m m' P) (r : Delta m' m'' P) : Delta m m'' P :=
  ⟨fun x no => (r.keep x no).trans (h.keep x no),r.live ∘ h.live,
    fun v => r.rights (h.rights v)⟩

theorem Delta.load (h : Delta m m' P) (x : Word) (n : Nat)
    (lim : x.toNat + n/8 ≤ 2^64)
    (off : ∀ j, x.toNat ≤ j → j < x.toNat + n/8 → ¬P j) :
    memLoad m' x n = memLoad m x n := by
  apply memLoad_congr
  intro i hi
  have e := addr x i (by omega)
  unfold bump at e
  unfold memByte
  rw [h.keep _ (off _ (by omega) (by omega))]

theorem Delta.bytes (h : Delta m m' P) (data : Resident m x bs)
    (lim : x.toNat + bs.length ≤ 2^64)
    (off : ∀ j, x.toNat ≤ j → j < x.toNat + bs.length → ¬P j) :
    Resident m' x bs := by
  apply data.kept (Nat.le_refl _)
  intro i lt
  have e := addr x i (by omega)
  exact h.keep _ (off _ (by omega) (by omega))

variable [Separate σ]

theorem storeDelta (m : σ) (s : X86.State σ) (v : BitVec n) (ok : Writable x (n/8)) :
    Delta m (memStore m x v) (Span x (n/8)) := by
  unfold Writable at ok
  have effect (t : X86.State σ) (e : t.external = memStore m x v) :
      Binary.Change { t with external := m } t x.toNat (x.toNat + n/8) :=
    Binary.store (v := v) e (by omega)
  refine ⟨fun z no => ?_,fun h => ⟨?_,?_,?_,?_⟩,?_⟩
  · exact (effect { s with external := memStore m x v } rfl).other z (by unfold Span at no; omega)
  · intro t e
    exact (effect t e).mapped (h.text _ rfl)
      (by rw [ServiceElf.address,ServiceElf.width]; change 0x100000000 + _ ≤ _; omega) (by omega)
  · exact fun t e _ _ ok => (effect t e).read (h.input _ rfl _ _ ok)
  · exact fun t e _ _ ok => (effect t e).write (h.output _ rfl _ _ ok)
  · exact fun _ _ hx => (effect { s with external := memStore m x v } rfl).rights (h.rmw _ _ hx)

  · exact fun r => (effect { s with external := memStore m x v } rfl).rights r

def Space (s : X86.State σ) (n : Nat) :=
  0x103ef1000 + n ≤ (stackPtr s).toNat ∧ (stackPtr s).toNat + 8 ≤ 0x103ff0000

omit [PhysicalMemory σ] [Bindings] translation events [MemoryModel σ] [DataModel σ] [Separate σ] in
theorem Space.slot (h : Space s n) (i : Nat) (le : i * 8 ≤ n) :
    (slotSP s i).toNat = (stackPtr s).toNat - i * 8 := by
  unfold Space at h
  induction i with
  | zero => simp [slotSP]
  | succ i ih =>
    have prev := ih (by omega)
    have eight : (8 : Word).toNat = 8 := rfl
    rw [slotSP,BitVec.toNat_sub_of_le (by change (8 : Word).toNat ≤ _; omega),prev]
    omega

omit [PhysicalMemory σ] [Bindings] translation events [MemoryModel σ] [DataModel σ] [Separate σ] in
theorem Space.push (h : Space s n) (le : 8 ≤ n) :
    (pushAddr s).toNat = (stackPtr s).toNat - 8 := h.slot 1 le

theorem Layout.lib (h : Layout s.external) (sp : Space s 8)
    (target : (stackTop s).toNat < memoryLimit σ) (pin : c.found image) :
    ToolsArgs.LibLayout c s := by
  have pos := sp.push (by decide)
  unfold Space at sp
  have ok : Writable (pushAddr s) 8 := .inr (by omega)
  have d : Delta s.external (libSpill s) (Span (pushAddr s) 8) := storeDelta _ s (gpr s 5) ok
  refine ⟨⟨?_,?_,target⟩,h.write ok⟩
  · intro t e
    have live : Layout t.external := e.symm ▸ d.live h
    exact live.code pin
  · intro t e
    have live : Layout t.external := e.symm ▸ d.live h
    refine ⟨live.read (.inl ok),?_,live.read (.inl (.inr (by omega))),?_⟩
    · rw [e]; exact h.self s _ ok (by decide) (by decide)
    · rw [e,d.load _ _ (by omega) (by unfold Span; intros; omega)]; rfl

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine
