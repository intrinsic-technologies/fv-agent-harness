import Kernel.Proofs.FsSyscallOpenQueueBody
import Kernel.Proofs.ProcessFilesOpenBody
import Kernel.Proofs.ProcessFilesResolvePlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.Signed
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

open Kernel.Proofs.Direct.ProcessFiles

theorem freeAtHandler {nr : Nat} (ent : AtDispatchEntry w e sig b j i ip k a)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y nr 0x200cae x)
    (mt : Matches x (view h)) (free : FreeTwo (traceWith e sig b j).cpu.external i) :
    FreeTwo (view h).ram i := by
  apply free.frame
  have fr : Frame FsRun.TableBytes (traceWith e sig b j).cpu.external (view h).ram :=
    (ent.frame.mono fun _ hp => FsRun.Records.input (FsRun.TableBytes.records hp)).trans
      ((toEntry fresh hd mt).mono fun _ hp => ⟨FsRun.Records.input (FsRun.TableBytes.records hp),
        Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.tables_outside hp i⟩)
  apply fr.mono
  rintro q ⟨d,lo,hi⟩
  change q.toNat < (Transport.fdAddr FsRun.lm i d).toNat + 2 at hi
  exact (FsRun.TableBytes.fd i d).2.2 q lo (by omega)

theorem resolveSigned (handler : KernelHandler w e sig)
    (entry : AllowedEntry i (view h)) (out : OpenCall (view h).regs (view h).ram (view c))
    (inputs : ResolveInputs w e i c) (kc : KernelState c) (hm : restricted w c.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (Resolve.CallTickS w e sig) cost t c
      (Resolve.Signed.CallResult w e sig t c 0x123fe10 0x203caf) := by
  refine Resolve.Signed.resolvePlanS handler inputs.ready kc hm out.pc out.sp ⟨by decide,by decide⟩
    out.fetch (out.proc.trans entry.proc) ?_ inputs.layout inputs.tree inputs.back inputs.slot ?_
    ?_ out.outputs (by decide) inputs.cwd inputs.parents
  · rw [out.buf]
    exact ⟨by decide,by decide⟩
  · rw [out.name]
    exact ⟨by decide,by decide⟩
  · rw [out.name,out.buf]
    decide

theorem openFrontP
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y 4 0x200cae x)
    (mt : Matches x (view h)) (entry : AllowedEntry i (view h))
    (rd : SlotModel.Ready w e h) (kc : KernelState h) (hm : restricted w h.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (OpenPhys w e sig b) cost l h (fun t c =>
      SegEnd w e sig b l h t c ∧ restricted w c.cpu.external ∧ HighCert.Ready w e c ∧
      KernelState c ∧ OpenResolved (view h).regs (view h).ram (view c) ∧
        ((view c).regs[0] ≠ 0 → (view c).regs[0].msb = true)) := by
  have pc : (view h).pc = 0x203c70 := mt.pc.trans hd.pc
  have handler : KernelHandler w e sig := kernelHandler call.env
  have front := followLeafP (b := b) (k := l) handler rd kc (AvoidCert.atPc pc
      (openCall (view h).regs (view h).flags (view h).ram i entry.proc entry.sp entry.cap))
  obtain ⟨m,path⟩ := RunGuardCold.Cost.bindVariable front
    (S := fun t c => SegEnd w e sig b l h t c ∧ restricted w c.cpu.external ∧
      HighCert.Ready w e c ∧ KernelState c ∧ OpenResolved (view h).regs (view h).ram (view c) ∧
        ((view c).regs[0] ≠ 0 → (view c).regs[0].msb = true)) (by
    rintro t c ⟨steps,first,z,inv,rel⟩
    have out := inv.transfer rel
    have inputs := resolveInputs src call pre ent hist fresh hd mt entry steps out.frame first.ready
    have hc := steps.fold (fun _ d => restricted w d.cpu.external) hm
      fun _ _ _ _ old _ hit => old.frame (hit.run.frame.mono fun _ hp => .inr (.inr hp))
    obtain ⟨p,_,resolve⟩ := resolveSigned (t := t) handler entry out inputs first.kernel hc
    refine ⟨p,(resolveTypedP (b := b) rd.world hc resolve).weaken ?_⟩
    intro u d result
    have second := resolveSegEnd b rd.world hc result.original
    obtain ⟨v,post,matchR⟩ := result.result
    exact ⟨first.trans second,result.memory,Paths.pathHighReady inputs.ready second,
      result.kernel,out.resolved entry.ret post.original matchR,by rw [matchR.regs]; exact post.bad⟩)
  exact ⟨18+m,by omega,path⟩

theorem openBodyQ
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) y)
    (hd : SysTransition.Handler y (4 : Addr).toNat 0x200cae x)
    (mt : Matches x (view h)) (entry : AllowedEntry i (view h))
    (rd : SlotModel.Ready w e h) (kc : KernelState h) (hm : restricted w h.cpu.external)
    (number : regRax (traceWith e sig b j).cpu = 4) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (OpenPhys w e sig b) cost l h (fun t c =>
      EndAtW w e sig b i l h t c ∧ (∃ owner, FsRun.Channels (traceWith e sig b) t owner) ∧
        ProcessDescriptors.Fixed Kernel.Proofs.selectedKernel (traceWith e sig b) t ∧
        (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧ Frame FilterBytes h.cpu.external c.cpu.external ∧
        (∃ z v, OpenResolved (view h).regs (view h).ram z ∧ Returned (view h).regs i z v ∧ Matches v (view c))) := by
  have hd4 : SysTransition.Handler y 4 0x200cae x := hd
  have frAH : Frame (fun q => Inputs q ∧ SlotModel.SysTransition.OutsideCall i q)
      a.cpu.external h.cpu.external := toEntry fresh hd mt
  have rtA : FsRun.RuntimeTables w a.cpu.external :=
    src.resources.tables.frame (ent.frame.mono fun _ hp => FsRun.Records.input hp)
  have rth : FsRun.RuntimeTables w h.cpu.external :=
    rtA.fields (frAH.mono fun _ hp =>
      ⟨FsRun.Records.input (FsRun.TableBytes.records hp),
        Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.tables_outside hp i⟩)
      fun p lo hi _ => rd.present p (FsRun.Records.input ⟨by omega,by omega⟩)
  obtain ⟨c1,pos,front⟩ := openFrontP src call pre ent hist fresh hd4 mt entry rd kc hm
  obtain ⟨m2,total⟩ := RunGuardCold.Cost.bindVariable front
    (S := fun t c => EndAtW w e sig b i l h t c ∧ (∃ owner, FsRun.Channels (traceWith e sig b) t owner) ∧
        ProcessDescriptors.Fixed Kernel.Proofs.selectedKernel (traceWith e sig b) t ∧
      (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧ Frame FilterBytes h.cpu.external c.cpu.external ∧
        (∃ z v, OpenResolved (view h).regs (view h).ram z ∧ Returned (view h).regs i z v ∧ Matches v (view c)))
    (by
    rintro t c ⟨s1,hmc,hrd,kcc,res,bad⟩
    have rtZ : FsRun.RuntimeTables w (view c).ram := rth.frame (res.frame.mono fun q hq =>
      ⟨FsRun.Records.input hq,fun s => by
        unfold FsRun.Records at hq
        unfold Scratch Window at s
        omega⟩)
    have uidZ : memLoad (view c).ram (Direct.ProcessRun.entryAddr i + 700) 32 ≠ 0 := by
      have e7 := Kernel.Proofs.Direct.ProcessRun.field_nat i (off := 700) (by decide)
      have hi := i.isLt
      have ld := res.frame.load (a := Kernel.Proofs.Direct.ProcessRun.fieldAddr i 700) (n := 32)
        ⟨by omega,by omega,fun q lo up => ⟨FsRun.Records.input (by unfold FsRun.Records; omega),
          fun s => by unfold Scratch Window at s; omega⟩⟩
      intro z
      exact entry.uid (ld.symm.trans z)
    obtain ⟨m3,body⟩ := bodyPlanP (b := b) (k := t) (SlotModel.kernelHandler call.env) hrd kcc hmc
      ⟨rfl,rfl,rfl,Frame.refl _⟩ res entry.proc bad rtZ uidZ
    refine ⟨m3,body.weaken ?_⟩
    rintro t2 c2 ⟨s2,v,⟨result,done,away⟩,vm⟩
    have seg := s1.trans s2
    have keepHC : Frame (fun q => Inputs q ∧ BodyKeep q ∧ ¬ CallerPrivate i q)
        h.cpu.external c2.cpu.external :=
      (((res.frame.mono fun _ hq => keepScratch (p := i) hq :
        Frame (OpenKeep i) (view h).ram (view c).ram)).trans done.keep).trans
        (vm.mem.mono fun _ hq => hq.1)
    have filterHC : Frame FilterBytes h.cpu.external c2.cpu.external :=
      (((res.frame.mono fun q hq => (awayScratch (awayOfFilter (p := i) q hq)) :
        Frame FilterBytes (view h).ram (view c).ram)).trans
        (away.mono fun q hq => awayOfFilter q hq)).trans
        (vm.mem.mono fun q hq => (awayOfFilter (p := i) q hq).1)
    have rtC : FsRun.RuntimeTables w c2.cpu.external :=
      done.tables.frame (vm.mem.mono fun _ hq => FsRun.Records.input hq)
    have en : EndAtW w e sig b i l h t2 c2 :=
      ⟨seg.body.map fun _ _ _ _ _ s => .inl s,seg.ready,seg.kernel,seg.kept,seg.data,
        seg.backing,seg.tables,seg.memory,seg.prior,seg.mx,
        by rw [vm.pc]; exact done.pc,by rw [vm.regs]; exact done.sp,
        by rw [vm.regs]; exact done.bx,by rw [vm.regs]; exact done.r15,keepHC,fun _ => rtC⟩
    have keepAC : Frame (FreshKeepW i) a.cpu.external c2.cpu.external :=
      (frAH.mono fun _ hq => ⟨hq.1.1,hq.1.2.1⟩).trans (keepHC.mono fun _ hq => ⟨hq.1.1,by
        rcases hq.1.2.2 with low | drv | pt
        · exact .inl low
        · exact .inr (.inl drv)
        · exact .inr (.inr (.inl pt)),hq.2⟩)
    have tab : OpenChan i a.cpu.external c2.cpu.external :=
      (((done.chanOf.pre (res.frame.mono chanResolve)).pre (frAH.mono fun q hq =>
        ⟨chanInputs q hq,
          Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.tables_outside hq.1 i⟩)).post
        (vm.mem.mono chanInputs))
    have path : Span e sig (RunGuardCold.Fresh.Tick w e sig b) k a t2 c2 :=
      (hist.map fun _ _ _ _ _ s => Or.inr (Or.inl s)).trans seg.body
    exact ⟨en,openChannelsAt src call pre ent path keepAC rtA rtC tab,
      openFixedAt src call pre ent path rtA rtC tab number
        (ServiceNoFile.allowed src ent fresh hd mt entry),
      by rw [vm.regs]; exact done.value,filterHC,_,_,res,result,vm⟩)
  exact ⟨c1+m2,by omega,total⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.Signed
