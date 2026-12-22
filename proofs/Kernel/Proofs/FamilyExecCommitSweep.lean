import Kernel.Proofs.FamilyExecCommitCalls
import Kernel.Proofs.PrepExecSweep

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open Kernel.Proofs.Registry.PC
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
local notation "lm" => KernelLinkMap.pinned

variable {x : View} {i : Fin 16} {s dest : Addr} {words : Nat} {U : Fin 4 → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem enterExecSplit (pc : x.pc = startPc true) (arg : x.regs[7] = proc lm i)
    (sp : x.regs[4] = s) (st : Room s 72) :
    Avoid.Bare Journal.kept 1 x (fun a => Journal.Cert 6 a (Entered x true i s)) := by
  have t := Room.next (n := 64) st
  have u := Room.next (n := 56) t
  have th : (s - 8#64).toNat + 8 = s.toNat ∧ (s - 8#64 - 8#64).toNat + 16 = s.toNat ∧
      (s - 8#64 - 8#64 - 8#64).toNat + 24 = s.toNat := st.three (by decide)
  have bounds := st
  unfold Room at bounds
  apply AvoidCert.atPc (pc := 0x202310) pc
  slot_avoid_step (⟨ip202310,unchanged⟩ : Mx.Fixed _ _) with [sp]
  · exact st.save (by decide)
  · exact Journal.above (by omega) (by omega)
  apply AvoidCert.done
  slot_avoid_step (mark _ _ ip202311 rfl unchanged) with [sp]
  slot_avoid_step (mark _ _ ip202314 rfl unchanged) with [sp]
  · exact t.save (by decide)
  · exact Journal.above (by omega) (by omega)
  slot_avoid_step (mark _ _ ip202316 rfl unchanged) with [sp]
  · exact u.save (by decide)
  · exact Journal.above (by omega) (by omega)
  slot_avoid_step (mark _ _ ip202317 rfl unchanged) with []
  slot_avoid_step (mark _ _ ip20231a rfl unchanged) with [Direct.PrepCert.Form.xor32X]
  refine AvoidCert.jump (mark _ _ ip20231d rfl unchanged)
    0x202329 (by decide +kernel) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,rfl⟩
  · simp
  · simp
  · simp [arg]
  · simp
  · intro k hk free
    simp at free
    simp (disch := omega)

def afterExecPush (x : View) (s : Addr) (i : Fin 16) :=
  6 + (sweepCost (save3 x.ram s x.regs[5] x.regs[14] x.regs[3]) true
    (s-8-8-8) (s-8) i 32 + 4)

omit [Kernel.Proofs.NetworkConfig] in
theorem closeExecSplit (v : Valid words x.ram) (hw : words ≤ 0x40000) (st : Room s 72)
    (low : dest.toNat < 2^30) (pc : x.pc = startPc true)
    (sp : x.regs[4] = s) (arg : x.regs[7] = proc lm i) (ret : memLoad x.ram s 64 = dest)
    (keep : ∀ q, U q → UsedAt (output x true s i) q) :
    Avoid.Bare (ReleaseP U) 1 x (fun a => Avoid.Cert (ReleaseP U)
      (afterExecPush x s i) a (Exit x true s dest i words)) := by
  apply ((enterExecSplit pc arg sp st).mono fun _ hp => ReleaseP.kept hp).weaken
  intro a tail
  unfold afterExecPush
  apply (ReleaseP.ofJournal (U := U) tail).bind
  intro y h
  have valid : Valid words y.ram := by rw [h.ram]; exact v.save st _ _ _
  have run := sweepExec (U := U) (words := words) valid hw h.sp st.loop h.bp h.pc h.ptr h.idx
    (by rw [h.ram]; exact keep) 32 (by decide)
  rw [h.ram] at run
  exact run.bind fun _ step => ReleaseP.ofJournal (U := U)
    (Journal.Checked.SlotModel.FsRecovery.Close.finish st ret low h step)

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.ProcessRun (entryAddr)
open Direct.FsRun (poolWords RuntimeTables pool_size)
open SlotModel.FsRecovery.Close (Exit ReleaseP UsedAt NoAllocationOn)
open Kernel.Proofs.Registry.PC
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {i : Fin 16} {k l : Nat} {o : StepObs}
  {U : Fin 4 → Prop} {x y : View} {Q : View → Prop}

def ExecSweepTick (i : Fin 16) (U : Fin 4 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => Avoid.Logged (ReleaseP U) w e sig k a c o ∧
    (a.cpu.RIP = KernelLinkMap.pinned.execCloexecPc → regRdi a.cpu = entryAddr i)

theorem ExecSweepTick.noAlloc (h : ExecSweepTick i U w e sig k a c o) :
    NoAllocationOn U a.cpu.external c.cpu.external :=
  .ofFrame (h.1.frame.mono fun _ hp => .inr hp)

theorem ExecSweepTick.peer (h : ExecSweepTick i U w e sig k a c o)
    {v : Fin 16} (ne : v ≠ i) (pc : a.cpu.RIP = KernelLinkMap.pinned.execCloexecPc) :
    regRdi a.cpu ≠ entryAddr v := by
  intro eq
  have same : (RoleLoader.proc v).toNat = (RoleLoader.proc i).toNat :=
    congrArg BitVec.toNat (eq.symm.trans (h.2 pc))
  rw [RoleLoader.proc_nat,RoleLoader.proc_nat] at same
  exact ne (Fin.ext (by omega))

def ExecPushCursor (i : Fin 16) (U : Fin 4 → Prop) (w : InitialWorld) (e : PlatformEnv)
    (b : PlatformState) (Q : View → Prop) : Resume.Assertion Nat :=
  fun n k c => Avoid.BareCursor (ReleaseP U) w e b Q n k c ∧ n ≤ 1 ∧
    (n ≠ 0 → regRdi c.cpu = entryAddr i)

theorem execPushNormal :
    Resume.Normal e sig (ExecSweepTick i U w e sig) (Resume.Eligible sig)
      (ExecPushCursor i U w e b Q) (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k a ⟨inv,le,arg⟩ more blocked
  obtain ⟨m,c,o,step,edge,log,post,carry⟩ :=
    Avoid.bareNormal (fun _ hp => ReleaseP.input hp) inv more blocked
  have zero : m = 0 := by omega
  exact ⟨m,c,o,step,edge,⟨log,fun _ => arg more⟩,⟨post,by omega,fun nz => (nz zero).elim⟩,carry⟩

theorem execPushPauses (handler : KernelHandler w e sig) :
    Resume.Pauses e sig (ExecSweepTick i U w e sig) (Resume.Eligible sig)
      (ExecPushCursor i U w e b Q) (fun n => n = 0) := by
  rintro n k a ⟨⟨h,seg,kept,data,mx,x,proof,mt⟩,le,arg⟩ more go
  have ip : inText a.cpu.RIP := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ _ =>
      have atSite : a.cpu.RIP = pc := mt.pc.trans hpc
      rw [atSite]
      exact site.site.bytes.1
  obtain ⟨d,c,o,r,p⟩ := handler h seg.segments ip go
  obtain ⟨keep,res⟩ := Kept.resume h p.ready p.trip p.mx
  have inp : ∀ q, ReleaseP U q → Inputs q := fun _ hp => ReleaseP.input hp
  refine ⟨_,c,p.trip.detour
    ⟨Avoid.pause inp (.enter p) ⟨fun _ => ip,h.masked⟩,fun _ => arg more⟩
    ⟨Avoid.pause inp (.leave p) (Journal.entered p),?_⟩,
    ⟨⟨p.ready,p.kernel seg,kept.trans keep,data.trans p.data,
      (Direct.Schedule.pauses_mxcsr p.kernelDetour.span).trans mx,x,proof,mt.trans res⟩,le,?_⟩,
    p.consumes⟩
  · have skip : d.cpu.RIP ≠ KernelLinkMap.pinned.execCloexecPc := by
      rw [p.trip.delivery.rip]
      decide
    exact fun eq => (skip eq).elim
  · intro nz
    change (view c).regs[7] = entryAddr i
    rw [res.regs]
    exact arg nz

theorem execPushPlan (handler : KernelHandler w e sig) (h : Ready w e b)
    (seg : KernelState b) (arg : regRdi b.cpu = entryAddr i)
    (proof : Avoid.Bare (ReleaseP U) 1 x Q) (mt : Matches x (view b)) :
    Resume.PlanCost e sig (ExecSweepTick i U w e sig) 1 k b
      (fun _ c => Ready w e c ∧ KernelState c ∧ Kept b c ∧ DataKept b c ∧
        c.cpu.MXCSR = b.cpu.MXCSR ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  have start : ExecPushCursor i U w e b Q 1 k b :=
    ⟨⟨h,seg,.refl _,.refl _,rfl,x,proof,mt⟩,by decide,fun _ => arg⟩
  refine .segment (Inv := ExecPushCursor i U w e b Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start execPushNormal
    (execPushPauses handler) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨⟨post,sc,kept,data,mx,y,fin,my⟩,_,_⟩
  cases fin with
  | done result => exact ⟨post,sc,kept,data,mx,y,result,my⟩

theorem SweepAt.plan (call : SweepAt i x y) (tables : RuntimeTables w x.ram)
    (handler : KernelHandler w e sig) (h : Ready w e b) (seg : KernelState b)
    (mt : Matches y (view b)) :
    Resume.PlanCost e sig
      (ExecSweepTick i (UsedAt (FsRecovery.Close.output y true 0x123fe98 i)) w e sig)
      (FsRecovery.Close.cost y true 0x123fe98 i) k b
      (fun _ c => Ready w e c ∧ KernelState c ∧ Kept b c ∧ DataKept b c ∧
        c.cpu.MXCSR = b.cpu.MXCSR ∧ ∃ z, Exit y true 0x123fe98 0x201c26 i poolWords z ∧
          Matches z (view c)) := by
  let pipes := UsedAt (FsRecovery.Close.output y true 0x123fe98 i)
  have split := FsRecovery.Close.closeExecSplit (U := pipes) (dest := 0x201c26)
    (FsRecovery.Close.runtime_valid (call.tables tables)) (Nat.le_of_lt pool_size.2.2)
    execSweepRoom (by decide) call.pc call.sp call.arg
    (by rw [call.ram]; exact word64_at _ _ _) (fun _ u => u)
  have arg : regRdi b.cpu = entryAddr i := by
    change (view b).regs[7] = entryAddr i
    rw [mt.regs]
    exact call.arg
  have cost : 1 + FsRecovery.Close.afterExecPush y 0x123fe98 i =
      FsRecovery.Close.cost y true 0x123fe98 i := by
    unfold FsRecovery.Close.afterExecPush FsRecovery.Close.cost
    rw [← Nat.add_assoc]
  rw [← cost]
  apply (execPushPlan handler h seg arg split mt).bind
  rintro j d ⟨ready,kernel,kept,data,mx,v,rest,mv⟩
  have tail := Avoid.follow (i := j) (fun _ hp => ReleaseP.input hp) handler ready kernel rest mv
  apply (tail.map (Q := ExecSweepTick i pipes w e sig) (fun _ _ _ _ _ tick =>
    ⟨tick.1,fun pc => (tick.2 pc).elim⟩)).weaken
  rintro _ _ ⟨post,sc,kept',data',mx',fin⟩
  exact ⟨post,sc,kept.trans kept',data.trans data',mx'.trans mx,fin⟩

theorem execSweepSkips (path : Span e sig (ExecSweepTick i U w e sig) k a l c)
    (state : traceWith e sig b k = a) (covered : CoveredPrefix e sig b k)
    {v : Fin 16} (ne : v ≠ i) : Direct.FsRun.SkipsExec (traceWith e sig b) k l v := by
  intro t lo hi _ pc
  exact ExecSweepTick.peer ((path.traced state covered).2.2 t lo hi) ne pc

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
