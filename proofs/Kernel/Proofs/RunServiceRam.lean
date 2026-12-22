import Kernel.Proofs.RunServiceQueue
import Kernel.Proofs.RxPost
import Kernel.Proofs.ServiceTailRegisters

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Guarantees
open scoped Service
open Service.Shadow (octets)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

openEnaInternals

variable {cfg : Ena.Config} {m n : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m}
  {q : IoQueue} {c : RxCompletion} {p id off : Nat}

abbrev cqBase (p : Nat) := 0x1605000 + p % 256 * 16
abbrev bufBase (id : Nat) := 0x1610000 + 2048 * id

def Entry (p : Nat) (a : Addr) : Prop :=
  cqBase p ≤ a.toNat ∧ a.toNat < cqBase p + 16

def RxRegion (a : Addr) : Prop :=
  (0x1605000 ≤ a.toNat ∧ a.toNat < 0x1606000) ∨
  (0x1610000 ≤ a.toNat ∧ a.toNat < 0x1620000)

theorem Entry.region {a : Addr} (h : Entry p a) : RxRegion a := by
  unfold Entry cqBase at h
  exact .inl (by omega)

theorem buffer_region {a : Addr} (h : RxPost.Buffer id a) : RxRegion a := by
  change id < 32 ∧ bufBase id ≤ a.toNat ∧ a.toNat < bufBase id + 2048 at h
  unfold bufBase at h
  exact .inr (by omega)

theorem writable (dma : cfg.dma = c6iMetalLayout.nicDma) {a : Addr} (h : RxRegion a) :
    cfg.deviceWritable a := by
  apply Or.inl
  rw [dma]
  change 0x1600000 ≤ a.toNat ∧ a.toNat < 0x1a00000
  unfold RxRegion at h
  omega

theorem store_ram (s : Kernel.Proofs.Checked.Ena.Step cfg m) (a len : Nat) (v : Nat → UInt8) (cause : DmaCause)
    (ok : ∀ i < len, cfg.deviceWritable (BitVec.ofNat 64 (a+i))) :
    ((List.range len).foldl (fun t i => putByte t (a+i) (v i) cause) s).ram =
      put s.ram a len v := by
  induction len with
  | zero => rfl
  | succ j ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,put_succ]
    unfold putByte
    rw [dite_eq_left (ok j (Nat.lt_succ_self _))]
    exact congrArg (fun r : Ram => r.insert (BitVec.ofNat 64 (a+j)) (v j))
      (ih (fun i hi => ok i (Nat.lt_succ_of_lt hi)))

theorem entry_ram (dma : cfg.dma = c6iMetalLayout.nicDma) (s : Kernel.Proofs.Checked.Ena.Step cfg m)
    (p a len v : Nat) (cause : DmaCause) (lo : cqBase p ≤ a) (hi : a + len ≤ cqBase p + 16) :
    (putField s a len v cause).ram = put s.ram a len (octets v) := by
  apply store_ram
  intro i lt
  apply writable dma
  apply Entry.region (p := p)
  unfold Entry
  have bound : cqBase p + 16 ≤ 0x1606000 := by unfold cqBase; omega
  rw [addr_nat (by omega)]
  omega

def status (p : Nat) (c : RxCompletion) : Nat :=
  (c.metadata.status.toNat &&& 0xfeffffff) + phase p 256 * 0x1000000

def cqRam (m : Ram) (p : Nat) (c : RxCompletion) : Ram :=
  let base := cqBase p
  let m := put m (base+4) 2 (octets c.len)
  let m := put m (base+6) 2 (octets c.id)
  let m := put m (base+8) 4 (octets c.metadata.hash.toNat)
  let m := put m (base+12) 2 (octets 0)
  let m := put m (base+14) 1 (octets c.metadata.offset.toNat)
  let m := put m (base+15) 1 (octets c.metadata.reserved.toNat)
  put m base 4 (octets (status p c))

theorem cq_ram (dma : cfg.dma = c6iMetalLayout.nicDma) (s : Kernel.Proofs.Checked.Ena.Step cfg m) (c : RxCompletion)
    (base : q.cqBase = 0x1605000) (depth : q.depth = 256) :
    (writeRxCq s q c).ram = cqRam s.ram q.head c := by
  have entry : ringEntry q.cqBase q.depth 16 q.head = cqBase q.head := by
    rw [base,depth]
    rfl
  dsimp only [writeRxCq,withQueue]
  rw [entry,depth]
  iterate 7 rw [entry_ram dma _ q.head _ _ _ _ (by omega) (by omega)]
  rfl

theorem cq_outside (m : Ram) (p : Nat) (c : RxCompletion) :
    Frame (fun a => ¬ Entry p a) m (cqRam m p c) := by
  have hi : cqBase p + 16 ≤ 0x1606000 := by unfold cqBase; omega
  unfold cqRam
  dsimp only
  iterate 6
    refine Frame.trans ?_ (Frame.block _ _ _ _ (by omega) ?_)
  all_goals first
    | exact Frame.block _ _ _ _ (by omega) (fun a ha => by unfold Entry at ha; omega)
    | intro a ha; unfold Entry at ha; omega

def Field (m : Ram) (a len v : Nat) : Prop :=
  ∀ i < len, peek m (BitVec.ofNat 64 (a+i)) = some (octets v i)

structure Descriptor (m : Ram) (p : Nat) (c : RxCompletion) : Prop where
  flags : Field m (cqBase p) 4 (status p c)
  length : Field m (cqBase p+4) 2 c.len
  request : Field m (cqBase p+6) 2 c.id
  offset : Field m (cqBase p+14) 1 c.metadata.offset.toNat

theorem descriptor (m : Ram) (p : Nat) (c : RxCompletion) : Descriptor (cqRam m p c) p c := by
  have hi : cqBase p + 16 ≤ 0x1606000 := by unfold cqBase; omega
  constructor <;> intro i lt <;> dsimp only [cqRam]
  all_goals
    repeat' rw [peek_put _ _ _ _ _ (by omega)]
    rw [addr_nat (by omega)]
    repeat' first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]
    rw [Nat.add_sub_cancel_left]

theorem Descriptor.frame (h : Descriptor m p c) (keep : Frame (Entry p) m n) :
    Descriptor n p c := by
  have hi : cqBase p + 16 ≤ 0x1606000 := by unfold cqBase; omega
  constructor <;> intro i lt
  all_goals
    rw [keep _ (by unfold Entry; rw [addr_nat (by omega)]; omega)]
    first | exact h.flags _ lt | exact h.length _ lt | exact h.request _ lt | exact h.offset _ lt

def Payload (m : Ram) (id off : Nat) (f : ByteArray) : Prop :=
  ∀ j < f.size, peek m (BitVec.ofNat 64 (bufBase id + off + j)) = some f[j]!

theorem Payload.frame {f : ByteArray} (h : Payload m id off f) (hid : id < 32)
    (span : off + f.size ≤ 2048) (keep : Frame (RxPost.Buffer id) m n) :
    Payload n id off f := by
  intro j hj
  rw [keep]
  · exact h j hj
  · refine ⟨hid,?_⟩
    change bufBase id ≤ _ ∧ _ < bufBase id + 2048
    have hi : bufBase id + 2048 ≤ 0x1620000 := by unfold bufBase; omega
    rw [addr_nat (by omega)]
    omega

theorem payload_ram (dma : cfg.dma = c6iMetalLayout.nicDma) (s : Kernel.Proofs.Checked.Ena.Step cfg m)
    (f : ByteArray) (cause : DmaCause) (hid : id < 32) (span : off + f.size ≤ 2048) :
    let t := putBytes s (bufBase id + off) f cause
    Payload t.ram id off f ∧ Frame (fun a => ¬ RxPost.Buffer id a) s.ram t.ram := by
  have hi : bufBase id + 2048 ≤ 0x1620000 := by unfold bufBase; omega
  have ok (i : Nat) (lt : i < f.size) :
      cfg.deviceWritable (BitVec.ofNat 64 (bufBase id + off + i)) := by
    apply writable dma
    right
    have lo : 0x1610000 ≤ bufBase id := by unfold bufBase; omega
    rw [addr_nat (by omega)]
    omega
  dsimp only [putBytes]
  rw [store_ram s _ _ (fun i => f[i]!) cause ok]
  constructor
  · intro j hj
    rw [peek_put _ _ _ _ _ (by omega),addr_nat (by omega),ite_eq_left (by omega),
      Nat.add_sub_cancel_left]
  · apply Frame.block _ _ _ _ (by omega)
    intro a ha
    change ¬ (id < 32 ∧ bufBase id ≤ a.toNat ∧ a.toNat < bufBase id + 2048) at ha
    omega

end Kernel.Proofs.Direct.RunService
