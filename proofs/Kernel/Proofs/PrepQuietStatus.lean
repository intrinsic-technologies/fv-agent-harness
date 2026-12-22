import Kernel.Proofs.Fill
import Kernel.Proofs.LoaderSpanScrub

namespace Kernel.Proofs.Direct.PrepQuiet

open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def fault (rax flags : Addr) : Bool :=
  condHolds 4 (StatusFlags.ofRFLAGS
    ((cmpSpec rax ((0xff#8).signExtend 64)).store flags))

theorem fault_iff (rax flags : Addr) :
    fault rax flags = true ↔ rax = 0xffffffffffffffff := by
  unfold fault
  rw [StatusFlags.ofRFLAGS_store]
  change (rax - 0xffffffffffffffff#64 == 0) = true ↔ _
  rw [beq_iff_eq,BitVec.sub_eq_iff_eq_add]
  exact Iff.rfl

theorem failure_fault (flags : Addr) : fault 0xffffffffffffffff flags = true :=
  (fault_iff _ _).mpr rfl

theorem success_fault {w : InitialWorld} (hw : valid w) (flags : Addr) :
    fault (bump (w.payload 3).size) flags = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have eq := congrArg BitVec.toNat ((fault_iff _ _).mp h)
  have bound := (key_length hw).2.1
  rw [(key_length hw).1] at bound
  rw [bump,addr_nat (by omega)] at eq
  change (w.payload 3).size = 0xffffffffffffffff at eq
  omega

def retained (p : Addr) : Prop :=
  ¬ Window 0x800000 0x4000 p ∧ ¬ Window 0x123fee0 16 p

theorem cleanup_frame {m r : Ram}
    (fr : Frame (Fill.outside 0x123fee0 0x800000 0x4000)
      (memStore m 0x123fee8 0x20ae5f#64) r) :
    Frame retained m r := by
  refine Frame.trans (Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_) (fr.mono ?_)
  · intro p hp lo hi
    simp only [retained, Window, BitVec.reduceToNat] at hp lo hi
    omega
  · intro p hp
    simp only [Fill.outside,Fill.away,retained,Window,BitVec.reduceToNat] at hp ⊢
    omega

theorem cleanup_return {m r : Ram} (fr : Frame retained m r)
    (ret : memLoad m 0x123fff8 64 = 0x20034b) : memLoad r 0x123fff8 64 = 0x20034b := by
  have safe : Inside retained 0x123fff8 8 := by
    refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    simp only [BitVec.reduceToNat] at lo hi
    unfold retained Window
    omega
  rw [fr.load safe,ret]

theorem cleanup_stage {m : Ram} (zero : Bytes m 0x800000 0x4000 (fun _ => 0)) :
    LoaderSpan.Zeroed m bootScratch := by
  intro p hp
  change 0x803000 ≤ p.toNat ∧ p.toNat < 0x804000 at hp
  have h := zero (p.toNat - 0x800000) (by omega)
  rw [Nat.add_sub_cancel' (by omega : 0x800000 ≤ p.toNat), BitVec.ofNat_toNat] at h
  exact h

end Kernel.Proofs.Direct.PrepQuiet
