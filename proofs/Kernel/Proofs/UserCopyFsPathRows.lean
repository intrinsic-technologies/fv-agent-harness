import Kernel.Proofs.UserCopyFsQueue
import Kernel.Proofs.UserCopyFsMkdir
import Kernel.Proofs.UserCopyFsPaths

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice.FamilyPaths.VisitMkdir
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (field lm)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry)
open SlotModel.FsRun.FamilyFiles (AllowedEntry)
open SlotModel.FsRun.FamilyFiles.VisitStatPath (FilterBytes)
open RunGuardCold.Fresh (HistKept EndAt)
open NetRun.DenialVisit (DebugProtection PhysicalEntry PhysicalTick PassiveEffects
  VisitInvariant ServiceVisits QueueRow QueueCut passivePlanKeep prefixVisitEffects transferHeld)
open SlotModel.SysTransition.Driver.Framed (Prefix)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

theorem pathVisitQueueU {rr : Addr}
    (pn : SlotModel.FsRun.Paths.PathNumber rr)
    (body : ∀ {w e sig b j n i ip k a l h y x},
      LaterUser w e sig b j (traceWith e sig b j) i → IssuedCall w e sig b j i n ip →
      Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a →
      AtDispatchEntry w e sig b j i ip k a →
      Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h →
      SlotModel.SysTransition.Fresh i (view a) y →
      SlotModel.SysTransition.Handler y rr.toNat 0x200cae x → Matches x (view h) →
      AllowedEntry i (view h) → SlotModel.Ready w e h → SlotModel.KernelState h →
      restricted w h.cpu.external →
      ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (CopyGuard.WithSite e sig i (SlotModel.FsRun.Paths.BodyTick w e sig b)) cost l h (fun t c =>
        EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
          Frame FilterBytes h.cpu.external c.cpu.external)) :
    CopyGuard.QueueRow (fun r _ _ _ => r = rr.toNat) AnswerStop := by
  have range : rr.toNat < 34 ∧ rr ≠ 34 ∧ rr ≠ 35 := by
    rcases pn with h | h | h | h <;> subst h <;> decide
  have deny : ∀ {s : TraceStates} {j : Nat} {i : Fin 16} {ip : Addr} {x : View},
      SlotModel.SysTransition.Origin s j i ip x → regRax (s j).cpu = rr →
      field (s j) i lm.procFsCapOff = 0 →
      SlotModel.SysTransition.Driver.Framed.NoCopy.Proof (SlotModel.FsRun.Paths.deniedCost rr) x
        (SlotModel.SysTransition.Answer i x SlotModel.FsRun.Paths.eacces) := by
    intro s j i ip x o nr cap
    have d := Kernel.Proofs.FsDenied.Kernel.Proofs.Direct.SlotModel.FsRun.VisitMkdir.Framed.deniedAnswer
      o (nr.symm ▸ pn) cap
    rw [nr] at d
    exact d
  intro _ _ _ _ _ _ _ _ lent request ok qcut
  refine capVisitQueueU SlotModel.FsRun.Paths.BodyTick range.1 range.2 deny
    (SlotModel.FsRun.Paths.deniedCost_pos rr)
    (fun hit => SlotModel.FsRun.Paths.BodyTick.check hit)
    (fun hb edge hit => SlotModel.FsRun.Paths.BodyTick.effects hb edge hit) ?_ lent request ok qcut
  intro w e sig b j n i ip k a l h y x src call pre ent hist fresh hd mt ae rd kc hm _
  obtain ⟨cost,pos,plan⟩ := body src call pre ent hist fresh hd mt ae rd kc hm
  exact ⟨cost,pos,plan.weaken fun out => ⟨.inl out.1,out.2⟩⟩

end Kernel.Proofs.Direct.Assembly.Slice.FamilyPaths.VisitMkdir

namespace Kernel.Proofs.Direct.CopyGuard
open Assembly.Slice
open Assembly.Slice.FamilyPaths.VisitMkdir (pathVisitQueueU)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem mkdirQueue : QueueRow (fun r _ _ _ => r = 12) AnswerStop := by
  intro _ _ _ _ _ _ _ _ lent request ok qcut
  refine pathVisitQueueU (rr := 12) (.inl rfl) ?_ lent request ok qcut
  intro w e sig b j n i ip k a l h y x src call pre ent hist fresh hd mt ae rd kc hm
  exact Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitMkdir.mkdirBodyF
    src call pre ent hist fresh hd mt ae rd kc hm

theorem rmdirQueue : QueueRow (fun r _ _ _ => r = 13) AnswerStop := by
  intro _ _ _ _ _ _ _ _ lent request ok qcut
  refine pathVisitQueueU (rr := 13) (.inr (.inl rfl)) ?_ lent request ok qcut
  intro w e sig b j n i ip k a l h y x src call pre ent hist fresh hd mt ae rd kc hm
  exact Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.bodyF .rmdir
    src call pre ent hist fresh hd mt ae rd kc hm

theorem unlinkQueue : QueueRow (fun r _ _ _ => r = 14) AnswerStop := by
  intro _ _ _ _ _ _ _ _ lent request ok qcut
  refine pathVisitQueueU (rr := 14) (.inr (.inr (.inl rfl))) ?_ lent request ok qcut
  intro w e sig b j n i ip k a l h y x src call pre ent hist fresh hd mt ae rd kc hm
  exact Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove.bodyF .unlink
    src call pre ent hist fresh hd mt ae rd kc hm

theorem renameQueue : QueueRow (fun r _ _ _ => r = 15) AnswerStop := by
  intro _ _ _ _ _ _ _ _ lent request ok qcut
  refine pathVisitQueueU (rr := 15) (.inr (.inr (.inr rfl))) ?_ lent request ok qcut
  intro w e sig b j n i ip k a l h y x src call pre ent hist fresh hd mt ae rd kc hm
  exact Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.FsRun.Rename.renameBody
    src call pre ent hist fresh hd mt ae rd kc hm

theorem queuePaths :
    QueueRow (fun r _ _ _ => 12 ≤ r ∧ r ≤ 15) AnswerStop := by
  intro w e sig b k i n ip ent call h
  have cases : ∀ r : Nat, 12 ≤ r ∧ r ≤ 15 → r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 := by
    intro r hr
    omega
  rcases cases _ h with nr | nr | nr | nr
  · exact mkdirQueue ent call nr
  · exact rmdirQueue ent call nr
  · exact unlinkQueue ent call nr
  · exact renameQueue ent call nr

end Kernel.Proofs.Direct.CopyGuard
