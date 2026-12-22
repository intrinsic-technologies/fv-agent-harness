import Kernel.Proofs.UserCopyFsQueue
import Kernel.Proofs.UserCopyFsOpen
import Kernel.Proofs.UserCopyFsChmod
import Kernel.Proofs.UserCopyFsStat

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard
open Assembly.Slice
open Assembly.Slice.FamilyPaths.VisitMkdir (capVisitQueueU)
open SlotModel.FsRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

theorem openQueue : QueueRow (fun r _ _ _ => r = 4) AnswerStop := by
  intro _ _ _ _ _ _ _ _ lent request ok qcut
  refine capVisitQueueU (rr := 4) (r := 0xfffffffffffffff3)
    (dcost := 162 + ((9 + 10) + (2 + (4 + 14))))
    SysOpen.OpenPhys (by decide) (by decide)
    (fun o nr cap => Kernel.Proofs.FsDenied.Kernel.Proofs.Direct.SlotModel.FsRun.OpenQueue.openDenied
      o nr cap) (by decide)
    (fun hit => hit.check) (fun hb edge hit => SysOpen.OpenPhys.effects hb edge hit) ?_ lent request ok qcut
  intro w e sig b j n i ip k a l h y x src call pre ent hist fresh hd mt ae rd kc hm nr
  obtain ⟨cost,pos,plan⟩ := Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.openBodyQ
    src call pre ent hist fresh hd mt ae rd kc hm nr
  exact ⟨cost,pos,Resume.PlanCost.weaken plan fun out =>
    ⟨.inr (.inl ⟨out.1,out.2.1,out.2.2.1⟩),out.2.2.2⟩⟩

theorem chmodQueue : QueueRow (fun r _ _ _ => r = 10) AnswerStop := by
  intro _ _ _ _ _ _ _ _ lent request ok qcut
  refine capVisitQueueU (rr := 10) (r := 0xfffffffffffffff3)
    VisitChmod.RowStep (by decide) (by decide)
    (fun o nr cap => Kernel.Proofs.FsDenied.Kernel.Proofs.Direct.SlotModel.FsRun.VisitChmod.chmodDenied
      o nr cap) (by decide)
    (fun hit => VisitChmod.RowStep.check hit)
    (fun hb edge hit => VisitChmod.RowStep.effects hb edge hit) ?_ lent request ok qcut
  intro w e sig b j n i ip k a l h y x src call pre ent hist fresh hd mt ae rd kc hm _
  obtain ⟨cost,pos,plan⟩ :=
    Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.FsRun.VisitChmod.chmodRowBodyF
      src call pre ent hist fresh hd mt ae rd kc hm
  exact ⟨cost,pos,Resume.PlanCost.weaken plan fun out => ⟨.inl out.1,out.2⟩⟩

theorem getdentsQueue : QueueRow (fun r _ _ _ => r = 11) AnswerStop := by
  intro _ _ _ _ _ _ _ _ lent request ok qcut
  refine capVisitQueueU (rr := 11) (r := 0xfffffffffffffff3)
    (dcost := 162 + ((9 + 10) + (2 + (4 + 14))))
    FamilyFiles.DentsVisit (by decide) (by decide)
    (fun o nr cap => Kernel.Proofs.FsDenied.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.dentsDenied
      o nr cap) (by decide)
    (fun hit => ⟨hit.2.strong,hit.2.1.2.2.2.2.1⟩)
    (fun hb edge hit => FamilyFiles.dentsVisitEffects hb edge hit) ?_ lent request ok qcut
  intro w e sig b j n i ip k a l h y x src call pre ent hist fresh hd mt ae rd kc hm _
  obtain ⟨cost,pos,plan⟩ :=
    Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.dentsBodyF
      src call pre ent hist fresh hd mt ae rd kc hm
  exact ⟨cost,pos,Resume.PlanCost.weaken plan fun out => ⟨.inl out.1,out.2⟩⟩

theorem chdirQueue : QueueRow (fun r _ _ _ => r = 16) AnswerStop := by
  intro _ _ _ _ _ _ _ _ lent request ok qcut
  refine capVisitQueueU (rr := 16) (r := 0xfffffffffffffff3)
    VisitChmod.RowStep (by decide) (by decide)
    (fun o nr cap => Kernel.Proofs.FsDenied.Kernel.Proofs.Direct.SlotModel.ChdirReplay.chdirClosedF
      o nr cap) (by decide)
    (fun hit => VisitChmod.RowStep.check hit)
    (fun hb edge hit => VisitChmod.RowStep.effects hb edge hit) ?_ lent request ok qcut
  intro w e sig b j n i ip k a l h y x src call pre ent hist fresh hd mt ae rd kc hm _
  obtain ⟨cost,pos,plan⟩ :=
    Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitChdir.chdirBodyF
      src call pre ent hist fresh hd mt ae rd kc hm
  refine ⟨cost,pos,Resume.PlanCost.weaken plan ?_⟩
  rintro _ _ ⟨en | en,nb,fr⟩
  · exact ⟨.inl en,nb,fr⟩
  · exact ⟨.inr (.inr en),nb,fr⟩

end Kernel.Proofs.Direct.CopyGuard
