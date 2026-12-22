import Kernel.Proofs.UserCopyCallerPlanReplay
import Kernel.Proofs.UserCopyCallerOut
import Kernel.Proofs.UserCopyCallerSite
import Kernel.Proofs.UserCopyTrackFollowKernel
import Kernel.Proofs.UserCopyFsMark
import Kernel.Proofs.UserCopyOtherSites

namespace Kernel.Proofs.Direct.CopyGuard.Fs
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel SlotModel.SysTransition
open SlotModel.SysTransition.Driver.Framed (fromGuard)
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept)
set_option autoImplicit false
set_option maxRecDepth 8192

variable {callerSlot : Fin 16} [Kernel.Proofs.NetworkConfig] {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i : Nat} {b : PlatformState} {n : Nat} {x : View} {Q : View → Prop} {P : Addr → Prop}

theorem follow (inp : ∀ p, P p → Inputs p) (handler : KernelHandler w e sig)
    (h : SlotModel.Ready w e b) (seg : KernelState b) (proof : OtherCert P n x Q)
    (mt : Matches x (view b)) :
    Caller.SlotCost callerSlot e sig (Registry.PC.Avoid.OtherStep P w e sig) n i b
      (fun _ c => SlotModel.Ready w e c ∧ KernelState c ∧ SlotModel.Kept b c ∧ DataKept b c ∧
        c.cpu.MXCSR = b.cpu.MXCSR ∧ ∃ y, Q y ∧ Matches y (view c)) :=
  (followOther inp handler h seg proof mt).map fun _ _ _ _ _ hit => hit.withSite (i := callerSlot)

end Kernel.Proofs.Direct.CopyGuard.Fs

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (WithRx)
set_option autoImplicit false
set_option maxRecDepth 8192

variable {callerSlot : Fin 16} [Kernel.Proofs.NetworkConfig] {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {C : Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop} {K : Addr → Prop}
  {n : Nat} {x : View} {Q : View → Prop}

theorem followSlotS {I : Resume.Post} {i : Nat} {b : PlatformState}
    (proof : ATrackUS (CopyGuard.Entry callerSlot) w C K D J n x Q) (safe : Protects w J)
    (handler : KernelHandler w e sig) (ready : Ready w e b) (state : KernelState b)
    (same : Direct.HighCert.Matches D x (view b))
    (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (policy : Policy e sig (Trace D J w e sig) D I) (inv : I i b)
    (pause : ∀ {k a c o}, KernelPauseStep w e sig k a c o → StoresAvoid K e sig k a) :
    CopyGuard.Caller.SlotCost callerSlot e sig
      (WithRx (NanoTime.Sys.WithControl (KernelCode.Checked D J w e sig (TameCheckS C K D J w e sig))))
      n i b (fun j c => I j c ∧ KernelResult D w e b Q c) :=
  proof.follow safe handler ready state same fr policy inv pause (CopyGuard.Caller.kernel handler)

end Kernel.Proofs.Direct.SlotModel.HighCert

namespace Kernel.Proofs.CopyReplay
open Lean Elab Command
set_option autoImplicit false

elab "fs_handler " "[" rules:copyReplayRule,* "] " "in " roots:ident+ : command => do
  let pairs : List (Name × Name) :=
    [(`Kernel.Proofs.Registry.PC.Avoid.followOther,
      `Kernel.Proofs.Direct.CopyGuard.Fs.follow),
     (`Kernel.Proofs.Registry.PC.Avoid.OtherSite,
      `Kernel.Proofs.Direct.CopyGuard.OtherSite),
     (`Kernel.Proofs.Registry.PC.Avoid.markOther,
      `Kernel.Proofs.Direct.CopyGuard.markOther),
     (`Kernel.Proofs.Registry.PC.Avoid.OtherCert,
      `Kernel.Proofs.Direct.CopyGuard.OtherCert),
     (`Kernel.Proofs.Registry.PC.PhysicalJournal.Cert,
      `Kernel.Proofs.Direct.CopyGuard.PhysicalJournal.Cert),
     (`Kernel.Proofs.Direct.NetRun.DenialVisit.LeafCert,
      `Kernel.Proofs.Direct.CopyGuard.LeafCert),
     (`Kernel.Proofs.Direct.NetRun.Pid.Checked,
      `Kernel.Proofs.Direct.CopyGuard.Fs.Mark),
     (`Kernel.Proofs.Direct.NetRun.Pid.stamp,
      `Kernel.Proofs.Direct.CopyGuard.Fs.stamp),
     (`Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Safe.Proof,
      `Kernel.Proofs.Direct.CopyGuard.Fs.Proof),
     (`Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.fileLeaf,
      `Kernel.Proofs.Direct.CopyGuard.Fs.fileLeaf),
     (`Kernel.Proofs.Direct.SlotModel.HighCert.ATrackS.follow,
      `Kernel.Proofs.Direct.SlotModel.HighCert.followSlotS)]
  let mut table := pairs.foldl (fun t p => t.insert p.1 p.2)
    Kernel.Proofs.Direct.CopyGuard.Caller.slotRules
  for r in rules.getElems do
    table := table.insert r.raw[0].getId r.raw[2].getId
  for (a,b) in table do
    unless (← getEnv).contains a do throwError "Unknown handler declaration {a}"
    unless (← getEnv).contains b do throwError "Unknown handler replacement {b}"
  let s : Substitution := ⟨`Kernel.Proofs.CopyTrack,table⟩
  liftTermElabM do
    discard <| (roots.forM fun r => Kernel.Proofs.Direct.CopyGuard.Caller.visit s r.getId).run {}
    for r in roots do
      unless (s.lookup (← getEnv) r.getId).isSome do
        throwError "No checked handler proof at {r.getId}"

end Kernel.Proofs.CopyReplay
