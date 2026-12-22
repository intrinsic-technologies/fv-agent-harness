import Kernel.Proofs.ProcessSetupVectorSpec
import Kernel.Proofs.ProcessSwitchStat
import Kernel.Proofs.ProcessFilesInitialFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSetup
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open RunGuardCold.Fresh (SegEnd finishAt)
open SlotModel (KernelHandler KernelState)
open SlotModel.SysTransition (IssuedCall)
open SlotModel.FsRun.FamilyFiles
open SlotModel.FsRun.FamilyFiles.FstatVisit
open SlotModel.FsRun.FamilyFiles.VisitStatPath (vOutPlan vFollowLeaf)
open ProcessSwitch (handlerEntry byUser)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h c : PlatformState} {k j n l u : Nat} {ip : Addr}

private def StatMetadata (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (u : Nat) (h : PlatformState) : Resume.Post := fun t d =>
  StatEnd w e sig b u h t d ∧ Frame FsRun.Metadata h.cpu.external d.cpu.external

private theorem fstatCopy (fd : FdContext w e 0 h) (handler : KernelHandler w e sig)
    (hm : restricted w h.cpu.external) (seg : SegEnd w e sig b u h k c)
    (buf : FstatBuffer (view h).regs (view h).ram (view c)) :
    ∃ cost, Resume.PlanCost e sig (FstatV w e sig 0 b) cost k c (StatMetadata w e sig b u h) := by
  have ctx := fd.ctx.after seg (fstatFrame buf.2)
  obtain ⟨steps,track⟩ := buf.1.track fd.proc ctx (by decide)
  have copy := vOutPlan (B := FstatStepK w e sig 0) (k := k) (base := b) handler ctx.ready
    seg.kernel (filesRestricted seg ctx.ready.world hm) (fd.root.after seg.kept)
    (fun hit => .inr ⟨hit,fun ne => (ne rfl).elim⟩) track
  refine ⟨steps+1+6,copy.bind ?_⟩
  rintro t d ⟨middle,y,res,mt⟩
  have back := buf.1.copied (.refl _) res mt.mem mt.pc mt.regs
  have saved := (fstatSaves (view h).regs (view h).ram fd.ret).frame buf.2
  have ep := back.finishFstat saved
  refine (vFollowLeaf (B := FstatStepK w e sig 0) (k := t) (base := b) handler middle.ready
    middle.kernel (fun hit => .inl hit) ep).weaken ?_
  rintro t' f ⟨_,last,z,out,rel⟩
  have total : Frame (fun p => Inputs p ∧ ¬ Scratch p) (view h).ram (view f).ram :=
    (fstatFrame (buf.2.trans back.frame)).trans ((out.ram ▸ rel.mem).mono fun _ hp => hp.1)
  refine ⟨out.endAt rel ((seg.trans middle).trans last) (fstatFrame (buf.2.trans back.frame))
    back.nonblocking,total.mono ?_⟩
  intro p hp
  refine ⟨FsRun.Records.input (FsRun.TableBytes.records (.inl hp)),?_⟩
  unfold FsRun.Metadata Window at hp
  unfold Scratch Window
  omega

private theorem fstatPlan (fd : FdContext w e 0 h) (handler : KernelHandler w e sig)
    (pc : (view h).pc = 0x202c00) (kc : KernelState h) (hm : restricted w h.cpu.external) :
    ∃ cost, Resume.PlanCost e sig (FstatV w e sig 0 b) cost u h (StatMetadata w e sig b u h) := by
  have path := prepareV (b := b) (l := u) fd handler pc kc hm
  obtain ⟨m,full⟩ := RunGuardCold.Cost.bindVariable path (S := StatMetadata w e sig b u h) (by
    intro k c test
    obtain ⟨cost,body⟩ := inspectV (b := b) (k := k) test.2 fd.slot fd.proc handler
      test.1.ready test.1.kernel
    obtain ⟨n,copy⟩ := RunGuardCold.Cost.bindVariable body (S := StatMetadata w e sig b u h)
      fun out => fstatCopy fd handler hm (test.1.trans out.1) out.2
    exact ⟨cost+n,copy⟩)
  exact ⟨_,full⟩

theorem serviceFstat (tables : DispatchTables)
    (answer : ServiceNonblocking)
    (sv : ServiceAt w e sig b k j l) (call : IssuedCall w e sig b j 0 n ip)
    (nr : regRax (traceWith e sig b j).cpu = 7) :
    ServiceCut w e sig b j l := by
  have ev := handlerEntry sv.entry
  by_cases bad : Assembly.Slice.FamilyFiles.FstatBad (traceWith e sig b) j 0
  · obtain ⟨_,pos,plan⟩ := fstatBadFramed call nr bad
    obtain ⟨t,d,jt,tl,_,_,v⟩ := byUser plan
      (fun s => (ordinaryCpu sv.boot.1 (.inl s)).priv) rfl ev.here.covered sv.lt sv.user.1
    have ready := Assembly.Slice.FamilyFiles.visitReady ev.here ev.src ev.log pos v.history jt v
    refine ⟨t,d,by omega,tl,sv.initial.metadata (v.records.mono ?_),
      (v.held 1 (by decide)).mono fun _ hp => SlotModel.Schedule.HeldBytes.ofParked hp,
      .inl ⟨_,ready⟩⟩
    intro p hp
    have tab : FsRun.TableBytes p := .inl hp
    exact ⟨tab.records,tab.call 0⟩
  obtain ⟨_,front⟩ := RunGuardCold.Fresh.VisitRead.entryPlan ev call (fun o => routedFstat o nr)
  obtain ⟨u,h,lu,ul,span,atH,_,hm,_,_,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩ :=
    byUser front (fun s => s.priv) rfl ev.here.covered sv.lt sv.user.1
  have pc : (view h).pc = 0x202c00 := by rw [mt.pc,hd.pc,nr]; rfl
  have fd := fdContext ev.src call pre ent hist fresh hd mt rd kp bad
  obtain ⟨_,body⟩ := fstatPlan (b := b) (u := u) fd (SlotModel.kernelHandler call.env) pc kc hm
  obtain ⟨t,c,ut,tl,_,atC,out,metadataFrame⟩ := byUser body
    (fun s => (bodyCpu sv.boot.1 (liftV s)).priv) atH (ev.cut span).covered ul sv.user.1
  have rp := finishAt ev.src call pre ent hist rd kp dk fresh hd mt out.1
  have initial := sv.initial.metadata (((tables ent fresh hd mt).mono fun _ hp => .inl hp).trans metadataFrame)
  exact answer sv call rp out.2 initial atC (by omega) tl

end Kernel.Proofs.Direct.ProcessSetup
