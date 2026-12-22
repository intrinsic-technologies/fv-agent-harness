import Kernel.Proofs.ProcessFilesChmodTail
import Kernel.Proofs.ProcessFilesReplay
import Kernel.Proofs.VisitChmodResolve

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.VisitChmod
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept EndAt)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open FamilyFiles (AllowedEntry ChmodCall ChmodResolved ResolveInputs)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a h : PlatformState} {j k l n : Nat} {i : Fin 16} {ip : Addr} {x y : View}

def Outcome (Q : View → Prop) (i : Fin 16) (h c : View) : Prop :=
  ∃ y z, ChmodResolved h.regs h.ram y ∧ Q y ∧ Result h.regs i y z ∧ Matches z c

def Resolved (Q : View → Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (a : PlatformState) : Resume.Post := fun t c =>
  Resolve.CallResult w e sig k a 0x123fe30 0x204342 t c ∧
    ((view c).regs[0] ≠ 0 → (view c).regs[0].msb = true) ∧ Q (view c)

abbrev Steps (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) :=
  BodyStep w e sig (Paths.BodyTick w e sig b)

theorem body {Q : View → Prop}
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Kernel.Proofs.Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y 10 0x200cae x)
    (mt : Matches x (view h)) (entry : AllowedEntry i (view h))
    (rd : SlotModel.Ready w e h) (kc : SlotModel.KernelState h) (hm : restricted w h.cpu.external)
    (resolver : ∀ {t c}, ChmodCall (view h).regs (view h).ram (view c) →
      Span e sig (KernelChecked w e sig) l h t c → KernelHandler w e sig →
      ResolveInputs w e i c → KernelState c → restricted w c.cpu.external →
      ∃ p, Resume.PlanCost e sig (Resolve.CallTickS w e sig) p t c (Resolved Q w e sig t c)) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (Steps w e sig b) cost l h (fun t c =>
      EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
      Outcome Q i (view h) (view c)) := by
  have pc : (view h).pc = 0x204310 := mt.pc.trans hd.pc
  have handler : KernelHandler w e sig := kernelHandler call.env
  have front := followLeafV (k := l) b handler rd kc (AvoidCert.atPc pc
    (FamilyFiles.Framed.chmodCall (view h).regs (view h).flags (view h).ram i
      entry.proc entry.sp entry.cap))
  suffices ∃ m, Resume.PlanCost e sig (Steps w e sig b) (14+m) l h (fun t c =>
      EndAt w e sig b l h t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
      Outcome Q i (view h) (view c)) by
    obtain ⟨m,path⟩ := this
    exact ⟨14+m,by omega,path⟩
  apply RunGuardCold.Cost.bindVariable
    (front.map (Q := Steps w e sig b) fun _ _ _ _ _ hit => .inl hit)
  rintro t c ⟨steps,first,z,inv,rel⟩
  have out := inv.transfer rel
  have inputs := FamilyFiles.resolveInputs src call pre ent hist fresh hd mt entry steps
    out.frame first.ready
  have hc := steps.fold (fun _ d => restricted w d.cpu.external) hm
    fun _ _ _ _ old _ hit => old.frame (hit.run.frame.mono fun _ hp => .inr (.inr hp))
  obtain ⟨p,resolve⟩ := resolver out steps handler inputs first.kernel hc
  suffices ∃ m, Resume.PlanCost e sig (Steps w e sig b) (p+m) t c (fun t' d =>
      EndAt w e sig b l h t' d ∧ (view d).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
      Outcome Q i (view h) (view d)) by
    obtain ⟨m,path⟩ := this
    exact ⟨p+m,path⟩
  apply RunGuardCold.Cost.bindVariable
    ((Paths.pathTypedS b rd.world hc resolve).map (Q := Steps w e sig b)
      fun _ _ _ _ _ hit => .inr hit)
  rintro u d ⟨result,bad,extra⟩
  have second := FamilyFiles.resolveSegEnd b rd.world hc result
  obtain ⟨v,post,matchR⟩ := result.result
  have ready := out.resolved entry.ret post matchR
  obtain ⟨n,proof⟩ := finish ready entry.proc bad
  refine ⟨n,((followLeafV (k := u) b handler result.ready result.kernel proof).map
    (Q := Steps w e sig b) fun _ _ _ _ _ hit => .inl hit).weaken ?_⟩
  rintro t' f ⟨_,last,z',done,matchF⟩
  have facts := FamilyFiles.ChmodDone.atReturn (w := w) (x := view h) ready entry.uid done.done matchF
    last.ready.present
  exact ⟨facts.endAt ((first.trans second).trans last),facts.value,view d,z',ready,extra,done,matchF⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.VisitChmod

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
copy_replay Kernel.Proofs.ChmodReplay [
  Kernel.Proofs.Registry.PC.Avoid.OtherSite => Kernel.Proofs.Direct.ProcessFiles.Ordinary.OtherSite,
  Kernel.Proofs.Registry.PC.Avoid.markOther => Kernel.Proofs.Direct.ProcessFiles.Ordinary.markOther,
  Kernel.Proofs.Registry.PC.Avoid.OtherCert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.OtherCert,
  Kernel.Proofs.Direct.NetRun.DenialVisit.LeafCert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.LeafCert,
  Kernel.Proofs.Registry.PC.Avoid.followOther =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.follow,
  Kernel.Proofs.Direct.NetRun.Pid.Checked =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.Mark,
  Kernel.Proofs.Direct.NetRun.Pid.stamp =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.stamp,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Safe.Proof =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.Proof,
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.fileLeaf =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.fileLeaf,
  Kernel.Proofs.Direct.SlotModel.SysTransition.costCarry =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.costCarry,
  Kernel.Proofs.Direct.RunGuardCold.Cost.bindVariable =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.bindVariable,
  Kernel.Proofs.Direct.Resume.PlanCost =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost,
  Kernel.Proofs.Direct.Resume.PlanCost.map =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.map,
  Kernel.Proofs.Direct.Resume.PlanCost.weaken =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.weaken,
  Kernel.Proofs.Direct.Resume.PlanCost.history =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.history
] in
  Kernel.Proofs.Direct.SlotModel.FsRun.VisitChmod.body
