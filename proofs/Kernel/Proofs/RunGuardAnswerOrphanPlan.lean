import Kernel.Proofs.RunGuardAnswerOrphanScan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan.Log
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (RoleBytes ProcStore RoleStep Roles fieldAddr field_nat)
open Registry.PC (protect skip detour)
open Registry.PC.Journal (kept_input entered)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {a b c : PlatformState} {o : StepObs} {n : Nat} {x : View} {Q : View → Prop}

def RoleChange (a c : PlatformState) : Prop :=
  Frame RoleBytes a.cpu.external c.cpu.external ∨
    ∃ j, ProcStore a c j 696 0#32 ∨ ProcStore a c j 688 0#64 ∨ ProcStore a c j 688 3#32

omit [Kernel.Proofs.NetworkConfig] in
theorem Allowed.roles {d : Write} (h : Allowed d)
    (fr : Frame RoleBytes (d.ram a.cpu.external) c.cpu.external) : RoleChange a c := by
  cases h with
  | quiet => exact .inl fr
  | detach j => exact .inr ⟨j,.inl fr⟩
  | release j => exact .inr ⟨j,.inr (.inl fr)⟩
  | zombie j => exact .inr ⟨j,.inr (.inr fr)⟩
  | status j code =>
    have addr := field_nat j (by decide : 720 ≤ 912)
    apply Or.inl
    refine Frame.trans ?_ fr
    refine Frame.afterWrite _ (fieldAddr j 720) code (Frame.refl _) (by omega) ?_
    rintro p ⟨v,hit⟩ lo hi
    unfold Window at hit
    by_cases eq : v.val = j.val <;> omega

omit [Kernel.Proofs.NetworkConfig] in
theorem RoleChange.step {s : TraceStates} (h : RoleChange (s i) c) (old : Roles s i) :
    RoleStep (s i) c := by
  rcases h with fr | ⟨j,h|h|h⟩
  · exact RoleStep.frame fr
  · exact RoleStep.orphan old h
  · exact (RoleStep.release h).1
  · exact (RoleStep.zombie h).1

structure Logged (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  kernel : KernelChecked w e sig k a c o
  safe : NicExec.SafeJournal (storesAt e (raiseSignal (sig k) a))
  roles : RoleChange a c
  files : Frame Registry.fileBytes a.cpu.external c.cpu.external
  mxcsr : c.cpu.MXCSR = a.cpu.MXCSR
  control : RunControl a

abbrev Step (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  protect (Logged w e sig)

theorem pause (p : KernelInterruption w e sig i a c o) (control : RunControl a) :
    Logged w e sig i a c o := by
  have log := Registry.PC.Journal.pause p control
  exact ⟨log.kernel,log.safe,.inl log.roles,log.files,log.mxcsr,log.control⟩

theorem logged {op : Form} {eff : Direct.Effect} {t : BusCpu}
    (ret : Retirement w e sig i a c o op)
    (issue : Issued e (raiseSignal (sig i) a) t eff)
    (svc : Nmi.LiveServiced w e (raiseSignal (sig i) a) t c o)
    (safe : Allowed eff.write)
    (mx : ∀ s : X86.State Unit, (op.book s).MXCSR = s.MXCSR) :
    Logged w e sig i a c o := by
  have fr := SysTransition.issueFrame (P := Registry.fileBytes) issue ret.before.world svc
    (fun _ hp => kept_input (.inr hp)) safe.files.2
  have mem := issue.ram
  rw [(raised_fields (sig i) a).2.2.2.2.1] at mem
  have tail := svc.frame
  rw [mem] at tail
  have roles : RoleChange a c :=
    safe.roles (tail.mono fun _ hp => (Inputs.stable ret.before.world (kept_input (.inl hp))).2)
  exact ⟨.inr ⟨op,ret⟩,issue.log.symm ▸ safe.files.1,roles,fr,ret.mxcsrOf mx,
    ⟨fun _ => ret.site.bytes.1,ret.before.masked⟩⟩

def KernelCursor (w : InitialWorld) (e : PlatformEnv) (b : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ c => Ready w e c ∧ KernelState c ∧ Kept b c ∧ DataKept b c ∧
      c.cpu.MXCSR = b.cpu.MXCSR ∧ ∃ x, Code n x Q ∧ Matches x (view c)

theorem kernelNormal :
    Resume.Normal e sig (Step w e sig) (Resume.Eligible sig) (KernelCursor w e b Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k a ⟨h,seg,kept,data,mx,x,proof,mt⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op site hpc guard safe cont =>
    have raised := h.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have atSite : a.cpu.RIP = pc := mt.pc.trans hpc
    obtain ⟨guard',eq⟩ := site.original.site.stable mt guard
    obtain ⟨c,o,edge,tracked,post,res,carry,t,issue,svc⟩ :=
      ordinary (op := op) h clear (atSite.symm ▸ site.original.site) guard'
    rw [eq] at res
    have ret : Retirement w e sig k a c o op :=
      ⟨h,seg.segments,clear,atSite.symm ▸ site.original.site,guard',tracked,t,issue,svc⟩
    rw [eq] at issue
    exact ⟨n,c,o,rfl,edge,⟨logged ret issue svc (safe _) site.original.stable,fun eq => site.skip (atSite.symm.trans eq)⟩,
      ⟨post,ret.kernel seg,kept.trans ret.kept,
        data.trans ret.data,(ret.mxcsrOf site.original.stable).trans mx,_,cont _,(mt.apply _).trans res⟩,carry⟩

theorem kernelPauses (handler : KernelHandler w e sig) :
    Resume.Pauses e sig (Step w e sig) (Resume.Eligible sig) (KernelCursor w e b Q)
      (fun n => n = 0) := by
  rintro n k a ⟨h,seg,kept,data,mx,x,proof,mt⟩ more go
  have no : skip a := fun eq => proof.pcLog.next more (mt.pc.symm.trans eq)
  have ip : inText a.cpu.RIP := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ _ =>
      have atSite : a.cpu.RIP = pc := mt.pc.trans hpc
      rw [atSite]
      exact site.original.site.bytes.1
  obtain ⟨d,c,o,r,p⟩ := handler h seg.segments ip go
  obtain ⟨keep,res⟩ := Kept.resume h p.ready p.trip p.mx
  exact ⟨_,c,detour p.trip no (pause (.enter p) ⟨fun _ => ip,h.masked⟩)
    (pause (.leave p) (entered p)),
    ⟨p.ready,p.kernel seg,kept.trans keep,data.trans p.data,
      (Direct.Schedule.pauses_mxcsr p.kernelDetour.span).trans mx,x,proof,mt.trans res⟩,p.consumes⟩

theorem follow (handler : KernelHandler w e sig) (h : Ready w e b) (seg : KernelState b)
    (proof : Code n x Q) (mt : Matches x (view b)) :
    Resume.PlanCost e sig (Step w e sig) n i b
      (fun _ c => Ready w e c ∧ KernelState c ∧ Kept b c ∧ DataKept b c ∧
      c.cpu.MXCSR = b.cpu.MXCSR ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  have start : KernelCursor w e b Q n i b := ⟨h,seg,.refl _,.refl _,rfl,x,proof,mt⟩
  refine .segment (Inv := KernelCursor w e b Q) (G := Resume.Eligible sig) (Next := fun n m => n = m+1)
    (Done := fun n => n = 0) start kernelNormal (kernelPauses handler) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,sc,kept,data,mx,y,fin,my⟩
  cases fin with
  | done result => exact ⟨post,sc,kept,data,mx,y,result,my⟩

end Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan.Log
