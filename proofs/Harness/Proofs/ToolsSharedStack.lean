import Harness.Proofs.ToolsSharedMemory

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.ToolsShared
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open _root_.JobChannel.Harness _root_.JobChannel.Harness.Tools ToolsArgs

variable {m m' m'' : Mem} {s t a u : CPU} {x y : Word} {P Q : Nat → Prop}
  {n i j k : Nat} {b : UInt8} {xs ys raw out buf : Bytes} {c : Region}

def Room (s : CPU) := 0x103ef0100 ≤ (stackPtr s).toNat ∧
  (stackPtr s).toNat+8 ≤ 0x103ff0000

theorem sub_nat {v : Word} (h : v.toNat ≤ x.toNat) :
    (x-v).toNat = x.toNat-v.toNat := BitVec.toNat_sub_of_le h

theorem Room.sp (h : Room s) (i : Nat) (hi : i ≤ 6) :
    (slotSP s i).toNat = (stackPtr s).toNat - i*8 := by
  unfold Room at h
  induction i with
  | zero => simp [slotSP]
  | succ i ih =>
    have prev := ih (by omega)
    have eight : (8 : Word).toNat = 8 := rfl
    rw [slotSP,sub_nat (by omega),prev]
    omega

theorem Room.slot (h : Room s) (i : Nat) (hi : i ≤ 120) :
    (ToolsArgs.slot s i).toNat = (stackPtr s).toNat - 8 - i := by
  have eq := h.sp 1 (by decide)
  unfold Room at h
  rw [ToolsArgs.slot,← BitVec.sub_eq_add_neg,sub_nat (by rw [BitVec.toNat_ofNat]; omega),eq,BitVec.toNat_ofNat]
  omega

def Spills (s : CPU) (k j : Nat) :=
  (stackPtr s).toNat ≤ j+k*8 ∧ j < (stackPtr s).toNat

theorem changeSaved (h : Room s) (k : Nat) (hk : k ≤ 6) :
    Changed s.external (savedMemory s k) (Spills s k) := by
  induction k with
  | zero => exact .refl
  | succ k ih =>
    have sp := h.sp (k+1) hk
    unfold Room at h
    rw [savedMemory]
    exact ((ih (by omega)).widen (by unfold Spills; intros; omega)).trans
      ((change _ _ _ (by omega)).widen (by unfold SpanAt Spills; intros; omega))

theorem savedValue (h : Room s) (l : Loaded s.external) (k : Nat) (hk : k ≤ 6)
    (i : Nat) (hi : i < k) :
    memLoad (savedMemory s k) (slotSP s (i+1)) 64 = gpr s (savedIndex i) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have sp := h.sp (k+1) hk
    have pos := h.sp (i+1) (by omega)
    have pre := (changeSaved h k (by omega)).live l
    unfold Room at h
    rw [savedMemory]
    by_cases last : i = k
    · subst i; exact pre.self _ _ (.inr (by omega)) (by decide) (by decide)
    · exact ((change _ _ _ (by omega)).load _ _ (by omega)
        (by unfold SpanAt; intros; omega)).trans (ih (by omega) (by omega))

theorem restore (h : Room s) (l : Loaded s.external) (target : (stackTop s).toNat < memoryLimit Mem)
    (d : Changed (savedMemory s 6) m P)
    (free : ∀ j, (stackPtr s).toNat ≤ j+48 → j < (stackPtr s).toNat+8 → ¬ P j) :
    ReturnLayout s m := by
  have ch := changeSaved h 6 (by decide)
  have endMem := d.live (ch.live l)
  refine ⟨?_,?_,target⟩
  · intro i hi t eq
    have sp := h.sp (i+1) hi
    have saved := savedValue h l 6 (by decide) i hi
    unfold Room at h
    subst m
    exact ⟨endMem.read (.inr (by omega)),(d.load _ _ (by omega)
      (fun j a b => free j (by omega) (by omega))).trans saved⟩
  · intro t eq
    subst m
    unfold Room at h
    refine ⟨endMem.read (.inr (by omega)),?_⟩
    change memLoad t.external (stackPtr s) 64 = memLoad s.external (stackPtr s) 64
    rw [d.load _ _ (by omega) (fun j a b => free j (by omega) (by omega)),
      ch.load _ _ (by omega) (by unfold Spills; intros; omega)]

theorem savedLayout (h : Room s) (l : Loaded s.external) (target : (stackTop s).toNat < memoryLimit Mem)
    (found : c.found ToolsElf.image) : SavedLayout c s := by
  refine ⟨restore h l target (Changed.refl (P := fun _ => False)) (by simp),?_,?_⟩
  · intro k hk t eq
    have ok : Loaded t.external := eq.symm ▸ (changeSaved h k (by omega)).live l
    have sp := h.sp (k+1) hk
    unfold Room at h
    exact ok.write (.inr (by omega))
  · intro k hk t eq
    have ok : Loaded t.external := eq.symm ▸ (changeSaved h k hk).live l
    exact ok.code found

theorem changeTag (h : Room s) :
    Changed (savedMemory s 6) (tagMemory s) (SpanAt (slot s 60) 4) := by
  have sp := h.slot 60 (by decide)
  unfold Room at h
  exact change _ (slot s 60) _ (by omega)

theorem tagStored (h : Room s) (l : Loaded s.external) :
    memLoad (tagMemory s) (slot s 60) 32 = dword s 7 := by
  have sp := h.slot 60 (by decide)
  have mem := (changeSaved h 6 (by decide)).live l
  unfold Room at h
  exact mem.self (slot s 60) _ (.inr (by omega)) (by decide) (by decide)

theorem textLayout (h : Room s) (l : Loaded s.external) (target : (stackTop s).toNat < memoryLimit Mem)
    (input : Resident s.external (gpr s 6) raw)
    (buf : gpr s 6 = 0x10001c0d0) (size : raw.length ≤ argsMax) : TextLayout s raw := by
  have pos : (gpr s 6).toNat = 0x10001c0d0 := by rw [buf]; rfl
  have pre := changeSaved h 6 (by decide)
  have tag := changeTag h
  have sp := h.slot 60 (by decide)
  have save := pre.live l
  refine ⟨savedLayout h l target toolArgsFound,?_,?_,restore h l target tag ?_⟩
  · intro t eq
    have ok : Loaded t.external := eq.symm ▸ save
    change DataWritable t (slot s 60) 4
    unfold Room at h
    exact ok.write (.inr (by omega))
  · intro t eq
    have ok : Loaded t.external := eq.symm ▸ tag.live save
    refine ⟨ok.code toolArgsFound,ok.bytes ?_ ?_⟩
    all_goals unfold Room at h; unfold argsMax at size
    · rw [eq]
      exact tag.bytes (pre.bytes input (by omega) (by unfold Spills; intros; omega))
        (by omega) (by unfold SpanAt; intros; omega)
    · exact .inl (by omega)
  · unfold Room at h; unfold SpanAt; intros; omega

end JobChannel.HTTPS.Agent.ToolsShared
