import Kernel.Proofs.ByteFrame
import Kernel.Proofs.Loop
import Kernel.Proofs.ByteMoves
import Kernel.Proofs.BusMemoryHighLogical

namespace Kernel.Proofs.Direct.HighCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def Modules (q : Addr) := 0x900000 ≤ q.toNat ∧ q.toNat < 0xe80000
def Dma (q : Addr) := 0x1600000 ≤ q.toNat ∧ q.toNat < 0x1a00000
def Readable (q : Addr) := Inputs q ∨ inRO q ∨ Dma q ∨ Modules q
def Writable (q : Addr) := Workspace q ∨ Dma q

structure Region (P : Addr → Prop) (m : Ram) (a p : Addr) (n : Nat) : Prop where
  mapping : BusMemory.High a p n ∨ (a = p ∧ Inside P p n)
  present : ∀ i, i < n → (peek m (p + bump i)).isSome

abbrev Read := Region Readable
abbrev Store := Region Writable

variable {P D D' : Addr → Prop} {m m' : Ram} {a p : Addr} {n k : Nat}

theorem Region.hi (h : Region P m a p n) : p.toNat + n ≤ 2^38 := by
  rcases h.mapping with high | ⟨_,lo⟩
  · exact high.hi
  · exact Nat.le_trans lo.1 (by decide)

theorem Region.sub (h : Region P m a p n) (i k : Nat) (fit : i+k ≤ n) :
    Region P m (a + bump i) (p + bump i) k := by
  refine ⟨?_,fun j hj => ?_⟩
  · rcases h.mapping with high | ⟨rfl,lo⟩
    · exact .inl (high.sub i k fit)
    · exact .inr ⟨rfl,lo.sub i k fit⟩
  · rw [BitVec.add_assoc,bump_add]
    exact h.present _ (by omega)

theorem Region.window (h : Region P m a p n) (i : Nat) (hi : i < n) :
    Window p.toNat n (p + bump i) := by
  have := h.hi
  unfold Window bump
  rw [addr_sum _ _ (by omega)]
  omega

theorem Region.frame (h : Region P m a p n) (hf : Frame (Window p.toNat n) m m') :
    Region P m' a p n := by
  refine ⟨h.mapping,fun i hi => ?_⟩
  rw [hf _ (h.window i hi)]
  exact h.present i hi

theorem Region.keep (h : Region P m a p n)
    (hp : ∀ q, (peek m q).isSome → (peek m' q).isSome) :
    Region P m' a p n := ⟨h.mapping,fun i hi => hp _ (h.present i hi)⟩

def Support (D : Addr → Prop) (q : Addr) :=
  Readable q ∧ (Dma q → D q) ∨ (2^32 ≤ q.toNat ∧ q.toNat < 2^38)

theorem Support.inputs (D : Addr → Prop) {q : Addr} (h : Inputs q) : Support D q := by
  refine .inl ⟨.inl h, fun hd => ?_⟩
  unfold Inputs InitialArg Workspace inData BootPT.area inBSS ModuleInput at h
  unfold Dma at hd
  omega

theorem Region.support (h : Region P m a p n) (sub : ∀ q, P q → Readable q)
    (stable : ∀ i, i < n → Dma (p + bump i) → D (p + bump i))
    (i : Nat) (hi : i < n) : Support D (p + bump i) := by
  rcases h.mapping with high | ⟨_,low⟩
  · exact .inr (high.byte hi)
  · exact .inl ⟨sub _ (low.byte i hi),stable i hi⟩

theorem Writable.readable {q : Addr} (h : Writable q) : Readable q := by
  rcases h with h|h
  · exact .inl (.inl h)
  · exact .inr (.inr (.inl h))

theorem Region.transfer (h : Region P m a p n) (sub : ∀ q, P q → Readable q)
    (stable : ∀ i, i < n → Dma (p + bump i) → D (p + bump i))
    (hf : Frame (Support D) m m') : Region P m' a p n := by
  refine ⟨h.mapping,fun i hi => ?_⟩
  rw [hf _ (h.support sub stable i hi)]
  exact h.present i hi

theorem Region.load (h : Read m a p (n/8))
    (stable : ∀ i, i < n/8 → Dma (p + bump i) → D (p + bump i))
    (hf : Frame (Support D) m m') : memLoad m' p n = memLoad m p n :=
  memLoad_congr fun i hi => congrArg (fun b : Option UInt8 => b.getD 0)
    (hf _ (h.support (fun _ => id) stable i hi))

def Allowed (m : Ram) : Write → Prop
  | .none => True
  | .store (n := n) p _ => ∃ a, Store m a p (n/8)

theorem Allowed.log {d : Write} (h : Allowed m d) (b : Uart.Bus) :
    (d.bus b).storesRev = d.journal.reverse ++ b.storesRev ∧
    (d.bus b).writesRev = b.writesRev := by
  cases d with
  | none => exact ⟨rfl,rfl⟩
  | @store n p v =>
    obtain ⟨a,h⟩ := h
    rcases h.mapping with high | ⟨_,low⟩
    · exact high.exact_log b v
    · exact BusMemory.exact_log b p v low.1

theorem Allowed.support {d : Write} (h : Allowed m d) (q : Addr) :
    (peek (d.ram m) q).isSome = (peek m q).isSome := by
  cases d with
  | none => rfl
  | @store n p v =>
    obtain ⟨a,h⟩ := h
    change (peek (memStore m p v) q).isSome = _
    by_cases within : Window p.toNat (n/8) q
    · obtain ⟨lo,hi⟩ := within
      have eq : p + bump (q.toNat - p.toNat) = q := by
        have := q.isLt
        unfold bump
        rw [addr_eq,addr_sum _ _ (by omega)]
        omega
      have hp := h.present (q.toNat - p.toNat) (by omega)
      rw [eq] at hp
      exact (memStore_isSome m p v q hp).trans hp.symm
    · exact congrArg Option.isSome (memStore_getElem?_of_ne m p v q
        (fun i hi eq => within (eq ▸ h.window i hi)))

structure Input [Bindings] (s : BusCpu) : Prop extends CpuInput s where
  root : s.CR3 = 0x1a00000
  tables : BootPT.Ready s.external.ram

def Verified (op : Form) : Prop :=
  ∀ [inst : Bindings] (tick : Addr), ReadsTime inst tick →
    ∀ (s : BusCpu), Input s → s.VMX_Operation_Mode = .Outside_VMX_Operation →
    Encoded s.RIP op.bytes → op.guard (project s) →
    let d := op.eval (project s) (sampleAt s op.bytes.length tick)
    Allowed s.external.ram d.write ∧ ∃ t : BusCpu, X86.Machine.step s = some (.next t) ∧
      residue t = op.book (eraseBus s) ∧ Realizes s t d

structure Matches (D : Addr → Prop) (x y : View) : Prop where
  pc : y.pc = x.pc
  regs : y.regs = x.regs
  flags : y.flags = x.flags
  mem : Frame (Support D) x.ram y.ram

variable {x y z : View} {J J' : Addr → UInt8 → Prop} {Q R : View → Prop}
variable {pc : Addr} {op : Form}

theorem Matches.refl (x : View) : Matches D x x := ⟨rfl,rfl,rfl,Frame.refl _⟩

theorem Matches.direct (h : Matches D x y) : Direct.Matches x y :=
  ⟨h.pc,h.regs,h.flags,h.mem.mono fun _ => Support.inputs D⟩

theorem Matches.trans (h : Matches D x y) (g : Matches D y z) : Matches D x z :=
  ⟨g.pc.trans h.pc,g.regs.trans h.regs,g.flags.trans h.flags,h.mem.trans g.mem⟩

theorem Matches.apply (h : Matches D x y) (d : Effect) :
    Matches D (d.apply x) (d.apply y) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  change Frame (Support D) (d.write.ram x.ram) (d.write.ram y.ram)
  cases d.write with
  | none => exact h.mem
  | store a v => exact h.mem.storeBoth a v

def Local (D : Addr → Prop) (op : Form) : Prop :=
  ∀ {x y}, Matches D x y → op.guard x →
    op.guard y ∧ ∀ sample, op.eval y sample = op.eval x sample

def Available (m : Ram) (p : Addr) := Support (fun _ => True) p ∧ (peek m p).isSome

def LocalPresent (op : Form) : Prop :=
  ∀ (x : View) (m : Ram), Frame (Available x.ram) x.ram m → op.guard x →
    op.guard {x with ram := m} ∧ ∀ sample, op.eval {x with ram := m} sample = op.eval x sample

structure Site (D : Addr → Prop) (pc : Addr) (op : Form) : Prop where
  checked : Verified op
  stable : Local D op
  bytes : Encoded pc op.bytes
  trace : BootPair.TraceStable op
  present : LocalPresent op

theorem Site.mono (s : Site D pc op) (d : ∀ p, D p → D' p) : Site D' pc op := by
  refine ⟨s.checked,?_,s.bytes,s.trace,s.present⟩
  intro x y h g
  apply s.stable _ g
  refine ⟨h.pc,h.regs,h.flags,h.mem.mono ?_⟩
  rintro p (⟨r,st⟩|hi)
  · exact .inl ⟨r,fun hd => d p (st hd)⟩
  · exact .inr hi

inductive Track (D : Addr → Prop) (J : Addr → UInt8 → Prop) :
    Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → Track D J 0 x Q
  | issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      Direct.Site pc op → x.pc = pc → op.guard x →
      (∀ sample, Track D J n ((op.eval x sample).apply x) Q) → Track D J (n+1) x Q
  | memory {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      Site D pc op → x.pc = pc → op.guard x →
      (∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ Workspace p → J p v) →
      (∀ sample, Track D J n ((op.eval x sample).apply x) Q) → Track D J (n+1) x Q

abbrev Cert := Track (fun _ => False) (fun _ _ => True)

theorem Track.ofDirect (h : Direct.Cert n x Q) : Track D J n x Q := by
  induction h with
  | done p => exact .done p
  | issue s eq g _ ih => exact .issue s eq g ih

theorem Cert.ofDirect (h : Direct.Cert n x Q) : Cert n x Q := Track.ofDirect h

theorem Track.bind (h : Track D J n x Q) (next : ∀ y, Q y → Track D J k y R) :
    Track D J (n+k) x R := by
  induction h with
  | done h => rw [Nat.zero_add]; exact next _ h
  | issue s eq g _ ih =>
    rw [Nat.succ_add]
    exact .issue s eq g fun sample => ih sample next
  | memory s eq g log _ ih =>
    rw [Nat.succ_add]
    exact .memory s eq g log fun sample => ih sample next

theorem Track.weaken (h : Track D J n x Q) (f : ∀ y, Q y → R y) : Track D J n x R :=
  h.bind (k := 0) fun y hy => .done (f y hy)

theorem Track.mono (h : Track D J n x Q) (d : ∀ p, D p → D' p)
    (j : ∀ p v, J p v → J' p v) : Track D' J' n x Q := by
  induction h with
  | done h => exact .done h
  | issue s eq g _ ih => exact .issue s eq g ih
  | memory s eq g log _ ih =>
    exact .memory (s.mono d) eq g (fun t p v h a => j p v (log t p v h a)) ih

theorem Track.iterate {cost limit : Nat} (I : Nat → View → Prop)
    (body : ∀ {i x}, i < limit → I i x → Track D J cost x (I (i+1)))
    {i x} (left : Nat) (count : i + left = limit) (h : I i x) :
    Track D J (cost * left) x (I limit) := by
  induction left generalizing i x with
  | zero =>
    have eq : i = limit := by omega
    exact .done (eq ▸ h)
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact (body (by omega) h).bind fun _ next => ih (by omega) next

theorem Track.atPc (eq : x.pc = pc) (p : Track D J n ⟨pc,x.regs,x.flags,x.ram⟩ Q) :
    Track D J n x Q := by
  rw [← eq] at p
  exact p

end Kernel.Proofs.Direct.HighCert
