import Kernel.Proofs.ProcessFilesOpenEffectBody
import Kernel.Proofs.ProcessFilesReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.Effect
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept TickOf SegEnd EndAtW BodyKeep CallerPrivate
  FreshKeepW finishAtW toEntry openChannelsAt openFixedAt)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles (AllowedEntry ResolveInputs Scratch
  resolveInputs resolveSegEnd)
open Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath (FilterBytes)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c h : PlatformState} {j n k l t : Nat} {i : Fin 16} {ip : Addr} {x y : View}

theorem openPlanWith {Q : View → Prop}
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y 4 0x200cae x)
    (mt : Matches x (view h)) (entry : AllowedEntry i (view h))
    (rd : SlotModel.Ready w e h) (kc : KernelState h) (hm : restricted w h.cpu.external)
    (resolve : ∀ {k : Nat} {a : PlatformState},
      OpenCall (view h).regs (view h).ram (view a) →
      Span e sig (KernelChecked w e sig) l h k a →
      KernelHandler w e sig → FamilyFiles.ResolveInputs w e i a →
      KernelState a → restricted w a.cpu.external →
      ∃ cost, Resume.PlanCost e sig (Resolve.CallTickS w e sig) cost k a (fun t c =>
        Resolve.CallResult w e sig k a 0x123fe10 0x203caf t c ∧
        ∃ z, Resolve.Signed.Post (view a) 0x123fe10 0x203caf z ∧ Matches z (view c) ∧ Q z)) :
    ∃ cost, Resume.PlanCost e sig (OpenPhys w e sig b) cost l h (fun t c =>
      SegEnd w e sig b l h t c ∧
      ∃ z v, OpenResolved (view h).regs (view h).ram z ∧ Q z ∧
        Returned (view h).regs i z v ∧ Matches v (view c)) := by
  have frAH : Frame (fun q => Inputs q ∧ SlotModel.SysTransition.OutsideCall i q)
      a.cpu.external h.cpu.external := toEntry fresh hd mt
  have rtA : FsRun.RuntimeTables w a.cpu.external :=
    src.resources.tables.frame (ent.frame.mono fun _ hp => FsRun.Records.input hp)
  have rth : FsRun.RuntimeTables w h.cpu.external :=
    rtA.fields (frAH.mono fun _ hp =>
      ⟨FsRun.Records.input (FsRun.TableBytes.records hp),
        Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.tables_outside hp i⟩)
      fun p lo hi _ => rd.present p (FsRun.Records.input ⟨by omega,by omega⟩)
  have pc : (view h).pc = 0x203c70 := mt.pc.trans hd.pc
  have handler : KernelHandler w e sig := kernelHandler call.env
  have front := followLeafP (b := b) (k := l) handler rd kc (AvoidCert.atPc pc
      (openCall (view h).regs (view h).flags (view h).ram i entry.proc entry.sp entry.cap))
  suffices ∃ m, Resume.PlanCost e sig (OpenPhys w e sig b) (18+m) l h (fun t c =>
      SegEnd w e sig b l h t c ∧
      ∃ z v, OpenResolved (view h).regs (view h).ram z ∧ Q z ∧
        Returned (view h).regs i z v ∧ Matches v (view c)) by
    obtain ⟨m,pl⟩ := this
    exact ⟨18+m,pl⟩
  apply RunGuardCold.Cost.bindVariable front
  rintro t c ⟨steps,first,y0,inv,rel⟩
  have out := inv.transfer rel
  have inputs := resolveInputs src call pre ent hist fresh hd mt entry steps out.frame first.ready
  have hc := steps.fold (fun _ d => restricted w d.cpu.external) hm
    fun _ _ _ _ old _ hit => old.frame (hit.run.frame.mono fun _ hp => .inr (.inr hp))
  obtain ⟨cost,walk⟩ := resolve out steps handler inputs first.kernel hc
  apply extendP first
  obtain ⟨r,tail⟩ := RunGuardCold.Cost.bindVariable (resolveTypedP (b := b) rd.world hc walk)
    (S := fun t' c' => SegEnd w e sig b t c t' c' ∧
      ∃ z v, OpenResolved (view h).regs (view h).ram z ∧ Q z ∧
        Returned (view h).regs i z v ∧ Matches v (view c')) (by
    rintro u d ⟨result,z,post,matchR,value⟩
    have second := resolveSegEnd b rd.world hc result
    have res : OpenResolved (view h).regs (view h).ram z :=
      out.resolved entry.ret post.original ⟨rfl,rfl,rfl,Frame.refl _⟩
    have rtZ : FsRun.RuntimeTables w z.ram := rth.frame (res.frame.mono fun q hq =>
      ⟨FsRun.Records.input hq,fun s => by
        unfold FsRun.Records at hq
        unfold Scratch Window at s
        omega⟩)
    have uidZ : memLoad z.ram (Direct.ProcessRun.entryAddr i + 700) 32 ≠ 0 := by
      have e7 := Kernel.Proofs.Direct.ProcessRun.field_nat i (off := 700) (by decide)
      have hi := i.isLt
      have ld := res.frame.load (a := Kernel.Proofs.Direct.ProcessRun.fieldAddr i 700) (n := 32)
        ⟨by omega,by omega,fun q lo up => ⟨FsRun.Records.input (by unfold FsRun.Records; omega),
          fun s => by unfold Scratch Window at s; omega⟩⟩
      intro z
      exact entry.uid (ld.symm.trans z)
    obtain ⟨m3,body⟩ := bodyPlanP (b := b) (k := u) handler
      (Paths.pathHighReady inputs.ready second) result.kernel result.memory
      matchR res entry.proc post.bad rtZ uidZ
    exact ⟨m3,body.weaken fun ⟨s,v,ret,matched⟩ =>
      ⟨second.trans s,z,v,res,value,ret,matched⟩⟩)
  exact ⟨cost+r,tail⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.Effect
