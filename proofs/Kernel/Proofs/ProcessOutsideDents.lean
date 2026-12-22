import Kernel.Proofs.ProcessOutsideDentsLeaf
import Kernel.Proofs.ProcessOutsideDentsCopy
import Kernel.Proofs.ProcessOutsideVisits
import Kernel.Proofs.ProcessOutsideHandler

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

copy_replay Kernel.Proofs.OutsideDents [
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Protected =>
    Kernel.Proofs.Direct.ProcessOutside.Save.Protected,
  Kernel.Proofs.Direct.NetRun.DenialVisit.Leaf =>
    Kernel.Proofs.Direct.ProcessOutside.Dents.MetadataLeaf,
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.leafHistory =>
    Kernel.Proofs.Direct.ProcessOutside.Dents.history,
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.vFollowLeaf =>
    Kernel.Proofs.Direct.ProcessOutside.Dents.vFollowLeaf,
  Kernel.Proofs.Direct.SlotModel.SysTransition.PhysKeep =>
    Kernel.Proofs.Direct.ProcessOutside.Dents.Physical,
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.OutStepS =>
    Kernel.Proofs.Direct.ProcessOutside.Dents.Output,
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.vOutPlanS =>
    Kernel.Proofs.Direct.ProcessOutside.Dents.vOutPlanS,
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.DentsLeaf =>
    Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.DentsLeaf,
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.DentsCopied.endAtF =>
    Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.DentsCopied.endAtF,
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.dentsPaired =>
    Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.dentsPaired
] in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.dentsBodyF

namespace Kernel.Proofs.Direct.ProcessOutside
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (IssuedCall)
open SlotModel.FsRun.FamilyFiles (allowedEntry)
open RunGuardCold.Fresh (Replied RepliedW FreshKeepW)
open Kernel.Proofs.OutsideDents.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles (DentsVisit dentsBodyF)
open ProcessFiles
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

namespace Dents

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h c : PlatformState} {j l t n : Nat} {i : Fin 16} {ip : Addr}

theorem span (path : Span e sig (DentsVisit w e sig b) l h t c) :
    Update h.cpu.external c.cpu.external := by
  apply metadata
  refine path.fold (fun _ d => Frame FsRun.Metadata h.cpu.external d.cpu.external)
    (.refl _) ?_
  rintro _ _ _ _ previous _ ⟨ordinary | offset | ⟨_,output⟩,_⟩
  · exact previous.trans (ordinary.1.1.frame.mono fun _ hp => .inl (.inr hp))
  · exact previous.trans (offset.1.1.frame.mono fun _ hp => .inl (.inr (.inl hp)))
  exact previous.trans output.2

theorem wide (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip) (rp : Replied w e sig b j i ip t c) :
    RepliedW w e sig b j i ip t c := by
  obtain ⟨k,u,pre,ent,path,desc,fr,kp,dk,same,mx,words⟩ := rp.route
  have keep := fr.mono (Q := FreshKeepW i) fun _ hp => hp.1
  exact ⟨⟨k,u,pre,ent,path.map (fun _ _ _ _ _ hit => .inl hit),desc,keep,kp,dk,mx,words⟩,
    rp.reply,rp.top,rp.state,rp.ready,rp.kernel,rp.memory,rp.prior,rp.tables,rp.io,rp.dma,
    RunGuardCold.Fresh.channelsOf src call pre ent path keep same,
    RunGuardCold.Fresh.fixedOf src call pre ent path same⟩

end Dents

theorem dentsRow (enter : Enter) (deny : Deny) (reply : WideReply) :
    Row (fun r => r = 11) := by
  intro w e sig b j i n ip t physical call num cov lt
  change (regRax (traceWith e sig b j).cpu).toNat = 11 at num
  by_cases cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0
  · exact deny physical call (by rw [num]; unfold CheckedNumber; decide) cap lt
  rcases enter physical call num (by decide) lt with early | ⟨l,lo,hi,keep,arrived⟩
  · exact .inl early
  obtain ⟨k,a,pre,ent,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩ := arrived
  have allowed := allowedEntry physical.src ent fresh hd mt cap
  obtain ⟨m,pos,run⟩ := dentsBodyF physical.src call pre ent hist fresh hd mt allowed rd kc hm
  rcases run.history.toPrefix t (Nat.le_of_lt hi) with
    ⟨u,c,steps,ut,_,elapsed,en,nb,_⟩ | ⟨c,steps⟩
  · have actual := (steps.traced rfl (cov.mono (Nat.le_of_lt hi))).2.1
    have rp := RunGuardCold.Fresh.finishAt physical.src call pre ent hist rd kp dk fresh hd mt en
    have frame := Update.trans keep (Dents.span steps)
    subst c
    exact reply physical call (Dents.wide physical.src call rp) nb (by omega) ut frame
  · have actual := (steps.traced rfl (cov.mono (Nat.le_of_lt hi))).2.1
    subst c
    exact .inl (Update.trans keep (Dents.span steps))

end Kernel.Proofs.Direct.ProcessOutside
