import Kernel.Proofs.ProcessFilesCloseReady
import Kernel.Proofs.ProcessFilesOpenReady
import Kernel.Proofs.FsRunReply

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessDescriptors.ResumeCells
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall raxCell rax_nat)
open SlotModel.ProcessRun (fdBytes)
open SlotModel.FsRecovery.SysClose (CloseRun closedRam)
open SlotModel.FsRecovery.Close (ReleaseP UsedAt)
open RunGuardCold (AnswerReady)
open RunGuardCold.Fresh (HistKept)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits Widen Leaf)
open Assembly.Slice (UserResources)
open ProcessFiles (openResult closeResult)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Fin 16} {j l n : Nat} {ip : Addr}

def Scheduled (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (j l : Nat) (P : Addr → Prop) : Prop :=
  ∃ t m, ∃ c : PlatformState, ∃ r, t < m ∧ m ≤ l ∧ ProcessView.Files.Applied (traceWith e sig b) j t ∧
    Frame P (traceWith e sig b t).cpu.external c.cpu.external ∧
    AnswerReady w e sig b (UserResources w) i r m c

theorem openCells (ent : PhysicalEntry LiveQueueVisits w e sig b j 1)
    (call : IssuedCall w e sig b j 1 n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 4)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    Scheduled w e sig b 1 j l (fdBytes 1) := by
  have src := ent.src.user
  have boot := ProcessRun.boot_now (src.system.roles.boot 1 (.inl src.runnable) (by decide)).1
  have fs : ProcessRun.field (traceWith e sig b j) 1 ProcessRun.lm.procFsCapOff = 1 := boot.fs
  obtain ⟨t,le,app,rp,nb,long,_⟩ :=
    openResult ent call nr (fun zero => absurd (fs.symm.trans zero) (by decide)) lt (.inl user)
  have cov : CoveredPrefix e sig b t := by
    obtain ⟨k,a,_,start,body,_⟩ := rp.route
    exact (body.traced start.state start.covered).1
  have chk := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
  have plan := RunGuardCold.Fresh.DescriptorPhysical.answerPhysF (cost := 1)
    call.env ent.here ent.src chk call rp long nb
  obtain ⟨m,d,span,bound,_,elapsed,⟨pick,res⟩,_⟩ :=
    KeyHandoff.before_user plan.history.toPrefix rfl cov (fun h => h.1.1.kernel.priv.1) le user
  refine ⟨t,m,d,_,by omega,bound,app,?_,pick.ready (by decide) res⟩
  have hist := span.map (Q := Registry.PC.Avoid.Step HistKept w e sig)
    fun _ _ _ _ _ s => SlotModel.FsRun.FamilyFiles.VisitStatPath.leafHistoryF s
  exact hist.fold (fun _ y => Frame (fdBytes 1) (traceWith e sig b t).cpu.external y.cpu.external)
    (Frame.refl _) (fun _ _ _ _ old _ hit =>
      old.trans (hit.1.frame.mono fun _ hp => .inr (.inl ⟨1,hp⟩)))

theorem closeCells (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 5)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    Scheduled w e sig b i j l FsRun.TableBytes := by
  obtain ⟨t,le,app,k,a,pre,src,m,h,x,y,hist,avoid,fresh,hd,mt,sel,kp,dk,rd,kc,kp2,dk2,
    v,ex,reply,vm⟩ := closeResult ent call nr lt (.inl user)
  have cov : CoveredPrefix e sig b t :=
    (avoid.traced (hist.traced src.state src.covered).2.1 (hist.traced src.state src.covered).1).1
  have plan := Registry.PC.Avoid.followOther (i := t) (sig := sig)
    (Widen.input fun _ hp => ReleaseP.input hp) (SlotModel.kernelHandler call.env) rd kc reply vm
  obtain ⟨u,d,span,bound,_,elapsed,rd',kc',kp',dk',_,z,⟨sch,tables,ram⟩,zm⟩ :=
    KeyHandoff.before_user plan.history.toPrefix rfl cov (fun s => s.1.1.kernel.priv.1) le user
  have tail := span.map
    (Q := Registry.PC.Avoid.Step (ReleaseP (UsedAt (closedRam x i))) w e sig)
    fun _ _ _ _ _ s => Leaf.original s
  have run : CloseRun w e sig b j i ip k a u d :=
    ⟨src,m,h,x,y,hist,avoid.trans tail,fresh,hd,mt,sel,kp,dk,rd',kc',kp2.trans kp',
      dk2.trans dk',z,v,sch,tables,ex,ram,zm⟩
  have body : Span e sig (RunGuardCold.Altered.Step w e sig) k a u d :=
    (hist.map fun _ _ _ _ _ s => RunGuardCold.Altered.Step.ofHistory s).trans
      ((avoid.trans tail).map fun _ _ _ _ _ s => RunGuardCold.Altered.Step.ofAvoid s fun _ hp => .inl hp)
  have order := app.order
  obtain ⟨r,post⟩ := run.post call ent.src pre body (by omega) (BitVec.eq_of_toNat_eq nr)
  have chk := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
  have pick : RunGuardCold.Altered.Pick w e sig b j n i ip r 1 u d :=
    ⟨ent.here,ent.src,chk,call,post⟩
  refine ⟨t,u,d,r,by omega,bound,app,?_,pick.ready (by decide)
    (run.resources call ent.src pre body post.tables)⟩
  have mid : Frame FsRun.TableBytes v.ram z.ram := by
    rw [ram]
    have := rax_nat i
    refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
    intro p hp lo hi
    have := hp.away i
    omega
  intro p hp
  exact (zm.mem p hp.records.input).trans
    ((mid p hp).trans (vm.mem p hp.records.input).symm)

end Kernel.Proofs.Direct.ProcessDescriptors.ResumeCells
