import Kernel.Proofs.PrepQuietCaller
import Kernel.Proofs.PrepQuietExit
import Kernel.Proofs.PrepQuietArgs
import Kernel.Proofs.PrepQuietCursor

namespace Kernel.Proofs.Direct.PrepQuiet

open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 1024
set_option maxHeartbeats 900000

variable {x y : View} {m : Ram} {a pc sp rax : Addr} {n : Nat}
variable {w : InitialWorld} {l : Loader}

theorem access (bank : Bank m)
    (location : (0x800000 ≤ a.toNat ∧ a.toNat+n ≤ 0x804000) ∨
      (0x123fee0 ≤ a.toNat ∧ a.toNat+n ≤ 0x1240000)) :
    PrepCert.Store m a n := by
  refine ⟨⟨by omega,⟨by omega,.inr (by omega)⟩,?_,⟨by omega,?_⟩⟩,⟨by omega,?_⟩⟩
  · intro i hi
    apply bank
    change 0x100000 ≤ (a + BitVec.ofNat 64 i).toNat ∧
      (a + BitVec.ofNat 64 i).toNat < 0x40000000
    rw [addr_sum _ _ (by omega)]
    omega
  · intro p hp
    unfold PrepCert.Scratch at hp
    omega
  · intro p hp
    rcases hp with text | tables | desc
    · unfold imm inText inRO at text
      omega
    · unfold BootPT.used at tables
      omega
    · omega

theorem Cursor.read (h : Cursor m rax pc sp x) (bank : Bank m)
    (fit : 0x123ffc8 ≤ sp.toNat ∧ sp.toNat+8 ≤ 0x1240000) :
    PrepCert.Read x.ram x.sp 8 := by
  change PrepCert.Read x.ram x.regs[4] 8
  rw [h.rsp,h.ram]
  exact (access bank (.inr ⟨by omega,fit.2⟩)).1

theorem Args.push (h : Args m x) (bank : Bank m) :
    PrepCert.Store x.ram (x.sp-8) 8 := by
  change PrepCert.Store x.ram (x.regs[4]-8) 8
  rw [h.ram,h.sp]
  exact access bank (.inr (by decide))

theorem Args.permit (h : Args m x) :
    PrepCert.Permit w l (.store (x.sp-8) (x.pc+5)) := by
  intro p lo up
  refine .inl (.inr (.inl ?_))
  · change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1600000
    change (x.regs[4]-8).toNat ≤ p.toNat at lo
    change p.toNat < (x.regs[4]-8).toNat + 8 at up
    rw [h.sp] at lo up
    change 0x123fee8 ≤ p.toNat at lo
    change p.toNat < 0x123fee8 + 8 at up
    omega

theorem Args.caller (h : Args m x) (bank : Bank m) (b : Sample) :
    Clear.Caller w l 0x123fee0 0x20ae5f 0x800000 0x800000 0x4000 (called x b) := by
  have present : Bank (called x b).ram := by
    rw [h.saved b]
    exact LoaderSpan.backed_store bank _ _
  refine ⟨?_,?_,?_,?_,fun _ => .inl ⟨rfl,access present (.inl (by decide))⟩,
    ?_,access present (.inr (by decide)),by decide,fun _ => by unfold Separate; decide,
    by unfold inText; decide,?_⟩
  · change x.pc+5+(0xffffc091#32).signExtend 64 = _
    rw [h.ip]
    decide +kernel
  · change (Vector.set x.regs 4 (x.regs[4]-8))[4] = _
    simp [h.sp]
  · change (Vector.set x.regs 4 (x.regs[4]-8))[7] = _
    simp [h.dst]
  · change (Vector.set x.regs 4 (x.regs[4]-8))[2] = _
    simp [h.size,bump]
  · intro p hp
    refine .inl (.inl ?_)
    change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
    change 0x800000 ≤ p.toNat ∧ p.toNat < 0x800000 + 0x4000 at hp
    omega
  · rw [h.saved b]
    exact word64_at _ _ _

theorem Args.backed (h : Args m x) (bank : Bank m) (b : Sample)
    (done : Clear.Post 0x123fee0 0x20ae5f 0x800000 0x800000 0x4000 (called x b) y) :
    Bank y.ram := by
  have start : Bank (called x b).ram := by
    rw [h.saved b]
    exact LoaderSpan.backed_store bank _ _
  exact fun a ha => done.grows a (start a ha)

end Kernel.Proofs.Direct.PrepQuiet
