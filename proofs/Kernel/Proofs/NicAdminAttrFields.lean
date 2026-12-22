import Kernel.Proofs.NicAdminAttrCases
import Kernel.Proofs.NicAdminAttrConfig
import Kernel.Proofs.NicAdminMacAdopt

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Registry NicAdmin NicAdmin.Submit
open EntryRestore.Handoff (StringStep)
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x d a c y z f g : PlatformState} {i j k l u t v : Nat}

open SlotModel.EgressRun.Filter (Template)
variable {p : Addr}

def attrStable (w : InitialWorld) (p : Addr) : Prop :=
  Attr.Config.kept w p ∧ ¬ Window 0x62a9dc 4 p

omit [Kernel.Proofs.NetworkConfig] in
theorem attrStable.fixed (hp : nicFixed w p) : attrStable w p := by
  have stack := hp.2.2.1
  have data := hp.2.2.2
  refine ⟨⟨hp.1,?_⟩,?_⟩ <;> unfold Window at stack data ⊢ <;> omega

omit [Kernel.Proofs.NetworkConfig] in
theorem attrStable.windows (hw : valid w)
    (hp : Window 0x123ffa8 56 p ∨ Window 0x123fe60 48 p ∨
      Window 0x62a9e4 8 p ∨ Window 0x62a9d8 4 p ∨ Window 0x62a9e0 2 p) :
    attrStable w p := by
  refine ⟨⟨Inputs.stable hw (.inl ?_),?_⟩,?_⟩
  · unfold Window at hp
    unfold Workspace
    omega
  all_goals unfold Window at hp ⊢; omega

theorem attrFrame (verdict : Attr.Validate.Verdict w e a y)
    (prep : Attr.Config.Prepared w e y z) (copied : Mac.Copy.Copied w e sig b z v f)
    (pub : Attr.Config.Published w e f c) :
    Frame (attrStable w) a.cpu.external c.cpu.external := by
  have start : Frame (attrStable w) a.cpu.external y.cpu.external :=
    verdict.frame.mono fun _ hp => hp.1.1
  have mid := start.trans (prep.frame.mono fun _ hp => hp.1)
  refine (mid.trans (copied.frame.mono ?_)).trans (pub.frame.mono fun _ hp => ⟨hp.1.1,hp.2⟩)
  intro p hp
  have no := hp.1.2.2
  refine ⟨hp.1.1,?_⟩
  unfold Window at no ⊢
  omega

theorem attrEqual (hw : valid w) (equal : NicExec.MacCompare.Equal f.cpu.external)
    (pub : Attr.Config.Published w e f c) : NicExec.MacCompare.Equal c.cpu.external := by
  intro j hj
  have src : Inside Workspace 0x123feb8 6 := by direct_bounds
  have dst : Inside Workspace 0x62a9c6 6 := by direct_bounds
  have left : Attr.Config.offResult w (0x123feb8 + bump j) := by
    refine ⟨Inputs.stable hw (.inl (src.byte j hj)),?_⟩
    unfold Window bump
    rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
    simp only [BitVec.reduceToNat]
    omega
  have right : Attr.Config.offResult w (0x62a9c6 + bump j) := by
    refine ⟨Inputs.stable hw (.inl (dst.byte j hj)),?_⟩
    unfold Window bump
    rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
    simp only [BitVec.reduceToNat]
    omega
  exact (pub.frame _ left).trans ((equal j hj).trans (pub.frame _ right).symm)

theorem attrTemplate (hw : valid w) (prep : Attr.Config.Prepared w e y z)
    (copied : Mac.Copy.Copied w e sig b z v f) (pub : Attr.Config.Published w e f c) :
    Template c.cpu.external := by
  refine (Attr.Config.templateAfter hw prep.template copied.frame).frame (pub.frame.mono ?_)
  intro p hp
  refine ⟨Inputs.stable hw (Inputs.bss ?_),?_⟩
  · unfold Window at hp
    unfold inBSS
    omega
  · unfold Window at hp ⊢
    omega

structure AttrFields (w : InitialWorld) (e : PlatformEnv) (x a c : PlatformState) : Prop where
  ready : NicBar.Ready w e c
  strings : StringStep a c
  fixed : Frame (nicFixed w) a.cpu.external c.cpu.external
  stack : Frame (Window 0x123ffa8 56) a.cpu.external c.cpu.external
  saved : Attr.Saved x.cpu.GPR c.cpu.external
  equal : NicExec.MacCompare.Equal c.cpu.external
  template : Template c.cpu.external
  pc : c.cpu.RIP = 0x209a8e
  sp : c.cpu.GPR[4] = 0x123fd60
  bp : c.cpu.GPR[5] = 0x123fe80
  r12 : c.cpu.GPR[12] = 0xb2d05e00
  tail : memLoad c.cpu.external 0x62a9e0 16 = 2
  off : memLoad c.cpu.external 0x62a9d8 32 = 0
  code : memLoad c.cpu.external 0x62a9dc 32 = 6
  counters : NicExec.Counters c.cpu.external

theorem AttrReply.adoptedFields (h : AttrReply w e sig b x l d u a)
    (verdict : Attr.Validate.Verdict w e a y)
    (prep : Attr.Config.Prepared w e y z) (copied : Mac.Copy.Copied w e sig b z v f)
    (pub : Attr.Config.Published w e f c) : AttrFields w e x a c := by
  have hw := pub.ready.cpu.world
  have fr := attrFrame verdict prep copied pub
  have keep : KeepsRegs [0,1,2,6,7] a.cpu.GPR c.cpu.GPR := by
    rw [pub.regs]
    exact ((verdict.keep.mono (by simp)).trans prep.keep).trans (copied.keep.mono (by simp))
  obtain ⟨_,sp,_,_,bp,r12,tail⟩ := h.fields
  have tailBytes : Inside (attrStable w) 0x62a9e0 2 :=
    ⟨by decide,by decide,fun _ lo hi => attrStable.windows hw (.inr (.inr (.inr (.inr ⟨lo,hi⟩))))⟩
  have flagBytes : Inside (attrStable w) 0x62a9d8 4 :=
    ⟨by decide,by decide,fun _ lo hi => attrStable.windows hw (.inr (.inr (.inr (.inl ⟨lo,hi⟩))))⟩
  exact ⟨pub.ready,((verdict.strings.trans prep.strings).trans copied.strings).trans pub.strings,
    fr.mono (fun _ => attrStable.fixed),fr.mono (fun _ hp => attrStable.windows hw (.inl hp)),
    h.saved.frame (fr.mono fun _ hp => attrStable.windows hw (.inr (.inl hp))),
    attrEqual hw copied.equal pub,attrTemplate hw prep copied pub,pub.pc,
    (keep 4 (by decide) (by decide)).trans sp,(keep 5 (by decide) (by decide)).trans bp,
    (keep 12 (by decide) (by decide)).trans r12,(fr.load (n := 16) tailBytes).trans tail,
    (fr.load (n := 32) flagBytes).trans h.caller.off,pub.code,
    h.caller.counters.frame (fr.mono fun _ hp => attrStable.windows hw (.inr (.inr (.inl hp))))⟩

end Kernel.Proofs.Direct.RunGuardCold
