import Kernel.Proofs.AssemblySliceFreshDebug

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.Elf
open SlotModel.Schedule (LoggedVisit HeldBytes ParkedBytes ChangeBytes)
open SlotModel.SysTransition (heldOther heldIret)
open ProcessRun (field field_load lm)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e source : PlatformEnv} {sig : SignalSchedule}
  {b x y start : PlatformState} {i k j l : Nat} {entry sp : Addr}

theorem InstalledAt.controller (src : InstalledAt w e sig b i) (hb : Booted pin w e b) :
    RoleLoader.Context (traceWith e sig b i).cpu.external 2
      (bump (elfEntry w.elfController)) 0x103feffc0 := by
  obtain ⟨⟨_,_,_,install⟩,_⟩ := src
  obtain ⟨_,_,_,_,_,_,input,_,_,_,_,ret,_,_,_,launch,_⟩ := install
  obtain ⟨_,_,_,_,_,_,first,trace⟩ := launch.via
  have init := input.initial.stable hb.1 ret.frame
  have other := (init.context .core).frame
    (first.frame.mono fun _ hp => SlotModel.Schedule.StartupBytes.context hp)
  exact trace.context other (by decide)

private theorem thirdHeld (visit : LoggedVisit w e sig 0 entry sp k x l y) :
    Frame (HeldBytes 2) x.cpu.external y.cpu.external := by
  obtain ⟨_,_,_,_,_,change,_,_,_,_,_,_,_,restore,pop,_,_,out,_⟩ := visit
  have after := (change.preserved 2).held.trans (heldOther restore (by decide))
  exact (after.trans (heldIret pop 2)).trans (out.entered.frame.mono fun _ hp => hp.input)

private theorem thirdContext (visit : LoggedVisit w e sig 0 entry sp k x l y) :
    Frame (RoleLoader.ContextRegion 2) x.cpu.external y.cpu.external := by
  have held := thirdHeld visit
  obtain ⟨_,_,_,_,_,change,_,fresh⟩ := visit
  have preserve := fresh.savedImageFrame 2
  intro p hp
  rcases hp with old | fx | mode
  · exact (preserve p (.inl old)).trans
      (change.frame p (ChangeBytes.context (by decide : (2 : Fin 16) ≠ 0) (.inl old)))
  · exact (preserve p (.inr fx)).trans
      (change.frame p (ChangeBytes.context (by decide : (2 : Fin 16) ≠ 0) (.inr (.inl fx))))
  · apply held p
    right
    unfold Kernel.Proofs.Direct.Window at mode ⊢
    rw [RoleLoader.proc_nat] at mode
    rw [Direct.Schedule.procTF_nat]
    omega

theorem Completed.controller (done : Completed w e source sig b start l)
    (hb : Booted pin w e b) (admin : AdminPath w e sig b) :
    FreshPeer 1 (traceWith e sig b l) (bump (elfEntry w.elfController)) 0x103feffc0 := by
  obtain ⟨i,_,_,_,_,_,first,_,req,_,_,_,out,_⟩ := done
  have installed := installedAtFirst hb admin first
  have initial := installed.controller hb
  have user := installed.2.1.1
  have state := installed.2.1.2.first.topology.2.2.1 2
  rw [ite_eq_left (by decide)] at state
  have run : field (traceWith e sig b i) 2 lm.procStateOff = 1 := state.2
  obtain ⟨_,_,pick,visit,_⟩ := out.reentered first req.call
  have ne : (2 : Fin 16) ≠ 0 := by decide
  have ctx := user.pickContext req.call.prior pick ne initial
  have held := (user.pickHeld req.call.prior pick ne).trans (thirdHeld visit.split)
  have fields := held.mono (Q := ParkedBytes 2) fun _ hp => HeldBytes.ofParked hp
  refine ⟨visit.owned,?_,ctx.frame (thirdContext visit.split),RoleLoader.Role.entryLow .core hb.1,
    by decide⟩
  exact UInt32.toBitVec_inj.mp ((field_load _ 2 (off := 688) (by decide)).symm.trans
    ((fields.load (n := 32) (ParkedBytes.state 2)).trans
      ((field_load _ 2 (off := 688) (by decide)).trans (congrArg UInt32.toBitVec run))))

end Kernel.Proofs.Direct.Assembly.Slice
