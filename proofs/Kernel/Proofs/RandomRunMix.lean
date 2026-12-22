import Kernel.Proofs.RandomRunBlockInit
import Kernel.Proofs.RandomRunRotate
import Kernel.Proofs.StoreRex

namespace Kernel.Proofs.Direct.RandomRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

structure Mixing (x : View) (count : BitVec 32) (pc : Addr) (y : View) : Prop
    extends BlockState x pc y where
  saved : memLoad y.ram 0x123fe0c 32 = count

def Segment (p q : Addr) (cost : Nat) : Prop :=
  ∀ {x y c}, Mixing x c p y → Cert cost y (Mixing x c q)

variable {a b d : Addr} {n k : Nat} {op : Form}

theorem Segment.thenDo (ab : Segment a b n) (bd : Segment b d k) :
    Segment a d (n+k) :=
  fun h => (ab h).bind fun _ g => bd g

theorem Segment.reg (site : Site a op) (r : BitVec 5)
    (sp : r.toNat ≠ 4) (bp : r.toNat ≠ 5)
    (safe : ∀ y : View, y.regs[5] = 0x123fe90 → op.guard y)
    (act : ∀ (y : View) (q : Sample), ∃ v f,
      op.eval {y with pc := a} q = Effect.mk b (y.put r v) f .none) :
    Segment a b 1 := by
  intro x y c h
  apply Cert.atPc h.ip
  refine .issue site rfl (safe _ h.bp) fun sample => ?_
  obtain ⟨v,f,eq⟩ := act y sample
  rw [eq]
  apply Cert.done
  refine ⟨⟨rfl,?_,?_,h.ptr,h.frame⟩,h.saved⟩
  · simp [Effect.apply,View.put,sp,h.sp]
  · simp [Effect.apply,View.put,bp,h.bp]

theorem Segment.spill (site : Site a op) (addr : Addr)
    (valid : (addr = 0x123fe08 ∨ 0x123fe10 ≤ addr.toNat) ∧ addr.toNat + 4 ≤ 0x123fe68)
    (safe : ∀ y : View, y.regs[5] = 0x123fe90 → op.guard y)
    (act : ∀ (y : View) (q : Sample), y.regs[5] = 0x123fe90 → ∃ v : BitVec 32,
      op.eval {y with pc := a} q = Effect.mk b y.regs y.flags (.store addr v)) :
    Segment a b 1 := by
  intro x y c h
  apply Cert.atPc h.ip
  refine .issue site rfl (safe _ h.bp) fun sample => ?_
  obtain ⟨v,eq⟩ := act y sample h.bp
  rw [eq]
  have num : addr.toNat = 0x123fe08 ∨ 0x123fe10 ≤ addr.toNat :=
    valid.1.imp_left fun e => by rw [e]; rfl
  have ptr : Separate addr 4 0x123fe00 8 := by unfold Separate; simp; omega
  have spill : Separate addr 4 0x123fe0c 4 := by unfold Separate; simp; omega
  apply Cert.done
  exact ⟨⟨rfl,h.sp,h.bp,(read_past _ _ v _ _ ptr).trans h.ptr,
    localStore h.frame (by omega) valid.2⟩,(read_past _ _ v _ _ spill).trans h.saved⟩

theorem ip206954 : Site 0x206954 (Form.load32 1 (.base 5 (.d8 0x90))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,Form.load32_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip20695a : Site 0x20695a (Form.store32 0 (.base 5 (.d8 0xc4))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,Form.store32_local _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip2069c0 : Site 0x2069c0 (rol32X 0x41 0xc5 0x10) :=
  ⟨rol32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem mix206954 : Segment 0x206954 0x206957 1 :=
  Segment.reg ip206954 1 (by decide) (by decide)
    (by intro y bp; direct_normalize; direct_guard [bp]) (fun _ _ => ⟨_,_,rfl⟩)

theorem mix20695a : Segment 0x20695a 0x20695d 1 :=
  Segment.spill ip20695a 0x123fe54 (by decide)
    (by intro y bp; direct_normalize; direct_guard [bp])
    (by intro y q bp; direct_normalize; rw [bp]; rfl)

theorem mix2069c0 : Segment 0x2069c0 0x2069c4 1 :=
  Segment.reg ip2069c0 13 (by decide) (by decide) (fun _ _ => trivial)
    (fun _ _ => ⟨_,_,rfl⟩)

end Kernel.Proofs.Direct.RandomRun
