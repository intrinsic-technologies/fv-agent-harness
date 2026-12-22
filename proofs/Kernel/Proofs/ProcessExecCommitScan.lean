import Kernel.Proofs.ProcessExecCommitPool
import Kernel.Proofs.UserCopyReplay
import Kernel.Proofs.FamilyExecSlotOrphan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Exec.Scan
open Kernel.Proofs.Direct.ProcessFiles.Ordinary (OtherSite)
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.LoaderBoundary (Avoids)
open Kernel.Proofs.Direct.RunGuardCold
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.FaultDispatch
open Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan
open Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan.Occupied
  (Supported Allowed KernelTick TrapTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option pp.structureInstances false

inductive Code : Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → Code 0 x Q
  | step {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      OtherSite pc op → x.pc = pc → op.guard x →
      (∀ q, Supported x.ram (op.eval x q).write) →
      (∀ q, Code n ((op.eval x q).apply x) Q) → Code (n+1) x Q

omit [Kernel.Proofs.NetworkConfig] in
theorem Code.issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form}
    (site : OtherSite pc op) (ip : x.pc = pc) (guard : op.guard x)
    (safe : ∀ q, OrphanScan.Occupied.Allowed (op.eval x q).write)
    (next : ∀ q, Code n ((op.eval x q).apply x) Q) : Code (n+1) x Q :=
  .step site ip guard (fun q => .inl (safe q)) next

omit [Kernel.Proofs.NetworkConfig] in
theorem Code.bind {n k : Nat} {x : View} {Q R : View → Prop}
    (h : Code n x Q) (next : ∀ y, Q y → Code k y R) : Code (n+k) x R := by
  induction h with
  | done p => rw [Nat.zero_add]; exact next _ p
  | step site ip g safe _ ih =>
    rw [Nat.succ_add]
    exact .step site ip g safe fun q => ih q next

copy_replay Kernel.Proofs.ExecCommitScan [
  Kernel.Proofs.Registry.PC.Avoid.OtherSite => Kernel.Proofs.Direct.ProcessFiles.Ordinary.OtherSite,
  Kernel.Proofs.Registry.PC.Avoid.markOther => Kernel.Proofs.Direct.ProcessFiles.Ordinary.markOther,
  Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan.Occupied.Code => Kernel.Proofs.Direct.ProcessFiles.Exec.Scan.Code,
  Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan.Occupied.Code.step => Kernel.Proofs.Direct.ProcessFiles.Exec.Scan.Code.step,
  Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan.Occupied.Code.done => Kernel.Proofs.Direct.ProcessFiles.Exec.Scan.Code.done,
  Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan.Occupied.Code.issue => Kernel.Proofs.Direct.ProcessFiles.Exec.Scan.Code.issue,
  Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan.Occupied.Code.bind => Kernel.Proofs.Direct.ProcessFiles.Exec.Scan.Code.bind
] in Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan.Occupied.orphanScan

omit [Kernel.Proofs.NetworkConfig] in
theorem orphanScan {x : View} {i : Fin 16} {code : BitVec 32}
    (pc : x.pc = 0x200ff7) (bx : x.regs[3] = Direct.ProcessRun.entryAddr i)
    (st : x.regs[14] = code.setWidth 64)
    (live : SlotModel.ProcessRun.Orphan.state x.ram i ≠ 0)
    (active : SlotModel.ProcessRun.Orphan.state x.ram i ≠ 3) :
    Code (2 + (SlotModel.ProcessRun.Orphan.scanCost i 16 x.ram + 5)) x (fun y =>
      y.pc = 0x201077 ∧ KeepsRegs [0,1,2] x.regs y.regs ∧
      y.ram = SlotModel.ProcessRun.Orphan.result x.ram i code) :=
  Kernel.Proofs.ExecCommitScan.Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan.Occupied.orphanScan pc bx st live active

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {a b : PlatformState} {Q : View → Prop} {x : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem Code.atCursor (proof : Code n x Q) (mt : Direct.Matches x (view b))
    (more : n ≠ 0) : inText b.cpu.RIP ∧ Registry.PC.skip b ∧ Before b.cpu.RIP := by
  cases proof with
  | done => exact (more rfl).elim
  | @step _ _ _ pc _ mark hpc _ _ _ =>
    have eq : b.cpu.RIP = pc := mt.pc.trans hpc
    unfold Registry.PC.skip
    rw [eq]
    exact ⟨mark.1.original.site.bytes.1,mark.1.skip,mark.2⟩

def KernelCursor (w : InitialWorld) (e : PlatformEnv) (a : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ b => Ready w e b ∧ KernelState b ∧ SlotModel.Kept a b ∧ DataKept a b ∧
    b.cpu.MXCSR = a.cpu.MXCSR ∧ ∃ x, Code n x Q ∧ Direct.Matches x (view b)

theorem kernelNormal :
    Resume.Normal e sig (WithBefore (KernelTick w e sig)) (Resume.Eligible sig) (KernelCursor w e a Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k b ⟨h,seg,keep,data,mx,x,proof,mt⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @step n x _ pc op mark hpc guard safe cont =>
    have raised := h.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) b) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have atSite : b.cpu.RIP = pc := mt.pc.trans hpc
    obtain ⟨guard',eq⟩ := mark.1.original.site.stable mt guard
    obtain ⟨c,o,edge,tracked,post,res,carry,t,issue,svc⟩ :=
      SlotModel.ordinary (op := op) h clear (atSite.symm ▸ mark.1.original.site) guard'
    have ret : Retirement w e sig k b c o op :=
      ⟨h,seg.segments,clear,atSite.symm ▸ mark.1.original.site,guard',tracked,t,issue,svc⟩
    have same := ret.mxcsrOf mark.1.original.stable
    rw [eq] at issue res
    have log : Avoids Physical.Fixed (storesAt e (raiseSignal (sig k) b)) := by
      rw [issue.log]
      exact Physical.avoid (safe _).allowed
    have fr := SysTransition.issueFrame (P := Physical.Fixed) issue h.world svc
      (fun _ hp => hp.input) (Physical.avoid (safe _).allowed).2
    exact ⟨n,c,o,rfl,edge,⟨⟨⟨.inr ⟨op,ret⟩,⟨fun _ => ret.site.bytes.1,h.masked⟩,
      fun hit => mark.1.skip (atSite.symm.trans hit),fun hit => mark.2.1 (atSite.symm.trans hit),
      same,fr,.inr log⟩,.issue h.world mt.mem (safe _) issue.log issue.ram svc⟩,atSite.symm ▸ mark.2⟩,
      ⟨post,ret.kernel seg,keep.trans ret.kept,data.trans ret.data,same.trans mx,
        _,cont _,(mt.apply _).trans res⟩,carry⟩

theorem kernelPauses (handler : KernelHandler w e sig) :
    Resume.Pauses e sig (WithBefore (KernelTick w e sig)) (Resume.Eligible sig) (KernelCursor w e a Q)
      (fun n => n = 0) := by
  rintro n k b ⟨h,seg,keep,data,mx,x,proof,mt⟩ more go
  obtain ⟨ip,skip,no⟩ := proof.atCursor mt more
  obtain ⟨d,c,o,r,p⟩ := handler h seg.segments ip go
  obtain ⟨save,res⟩ := SlotModel.Kept.resume h p.ready p.trip p.mx
  have enter := KernelInterruption.enter p
  have leave := KernelInterruption.leave p
  have stable : ∀ q, Direct.Inputs q → Resume.StableByte w q :=
    fun _ hp => Direct.Inputs.stable h.world hp
  have fixed := fun q (hp : Physical.Fixed q) => stable q hp.input
  refine ⟨_,c,p.trip.detour ?_ ?_,
    ⟨p.ready,p.kernel seg,keep.trans save,data.trans p.data,
      (leave.mxcsr.trans enter.mxcsr).trans mx,x,proof,mt.trans res⟩,p.consumes⟩
  · exact ⟨⟨⟨.inl enter,⟨fun _ => ip,h.masked⟩,skip,no.1,enter.mxcsr,enter.stable.mono fixed,.inl enter⟩,
      .inl ⟨enter,enter.stable.mono stable⟩⟩,no⟩
  · refine ⟨⟨⟨.inl leave,Registry.PC.Journal.entered p,?_,?_,leave.mxcsr,leave.stable.mono fixed,
      .inl leave⟩,.inl ⟨leave,leave.stable.mono stable⟩⟩,by rw [p.trip.delivery.rip]; unfold Before; decide⟩
    · unfold Registry.PC.skip
      rw [p.trip.delivery.rip]
      decide
    · rw [p.trip.delivery.rip]
      decide

theorem followKernel (handler : KernelHandler w e sig) (h : Ready w e a) (seg : KernelState a)
    (proof : Code n x Q) (mt : Direct.Matches x (view a)) :
    Resume.PlanCost e sig (WithBefore (KernelTick w e sig)) n k a (fun _ c =>
      Ready w e c ∧ KernelState c ∧ SlotModel.Kept a c ∧ DataKept a c ∧
      c.cpu.MXCSR = a.cpu.MXCSR ∧ ∃ y, Q y ∧ Direct.Matches y (view c)) := by
  have start : KernelCursor w e a Q n k a := ⟨h,seg,.refl _,.refl _,rfl,x,proof,mt⟩
  refine .segment (Inv := KernelCursor w e a Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start kernelNormal
    (kernelPauses handler) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,sc,keep,data,mx,y,fin,my⟩
  cases fin with
  | done result => exact ⟨post,sc,keep,data,mx,y,result,my⟩
end Kernel.Proofs.Direct.ProcessFiles.Exec.Scan

namespace Kernel.Proofs.Direct.ProcessFiles.Exec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.ProcessRun (fieldAddr field_nat)
open SlotModel.ProcessRun (exitStatus)
open SlotModel.ProcessRun.Orphan (active_state frame_live)
open SlotModel.ProcessRun.Family
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {b a c f z : PlatformState} {k l t j : Nat} {ip : Addr} {irq : Prop} {P : Ram → Prop}

omit [Kernel.Proofs.NetworkConfig] in
private theorem fieldMetadata (m : Ram) (i : Fin 16) {off n : Nat} (v : BitVec n)
    (hi : off + n/8 ≤ 912) : Frame FsRun.Metadata m (memStore m (fieldAddr i off) v) := by
  have := field_nat i (off := off) (by omega)
  have := i.isLt
  refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
  intro p hp lo high
  unfold FsRun.Metadata Window at hp
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem scanMetadata (h : SlotModel.FaultDispatch.OrphanScan.Physical.Action e sig k a c irq) :
    Frame FsRun.Metadata a.cpu.external c.cpu.external := by
  have input : ∀ p, FsRun.Metadata p → Inputs p := fun _ hp =>
    FsRun.Records.input (FsRun.TableBytes.records (.inl hp))
  rcases h with ⟨_,fr⟩ | ⟨d,ok,_,fr⟩
  · exact fr.mono input
  refine Frame.trans ?_ (fr.mono input)
  cases ok with
  | quiet => exact .refl _
  | detach v => exact fieldMetadata _ v (off := 696) 0#32 (by decide)
  | release v => exact fieldMetadata _ v (off := 688) 0#64 (by decide)
  | status v code => exact fieldMetadata _ v (off := 720) code (by decide)
  | zombie v => exact fieldMetadata _ v (off := 688) 3#32 (by decide)

theorem scanMove (move : Transfer P) (hw : valid w)
    (path : Span e sig (SlotModel.FaultDispatch.OrphanScan.Occupied.KernelTick w e sig) k a l c) :
    P a.cpu.external → P c.cpu.external := by
  intro old
  refine path.fold (fun _ y => P y.cpu.external) old ?_
  intro t x y o prev _ hit
  have step := hit.physical.logged.1
  exact passiveMetadata move step.files (scanMetadata hit.action.physical)
    ((SlotModel.ClockRow.checkedOutside step.kernel).mono fun _ hp => poolOutside hw hp) prev

theorem scanPlan (h : ExecOrphan w e sig i l f t z)
    (v : ExecFailed w e sig b i j a l f) (hb : Booted pin w e b)
    (cut : CommitInput w e sig b k i ip j a) :
    Ordinary.Cost e sig (SlotModel.FaultDispatch.OrphanScan.Occupied.KernelTick w e sig)
      (2 + (SlotModel.ProcessRun.Orphan.scanCost i 16 z.cpu.external + 5))
      t z (ExecScanned w e sig i f t z) := by
  have live : Transport.live Direct.ProcessRun.lm f i := .inl (v.runnableFrom cut)
  have alive := RunGuardCold.orphanLive live h.entry.roles
  obtain ⟨used,active⟩ := active_state ((frame_live (c := z) (.refl _) i).mp alive)
  have cert := Scan.orphanScan (x := view z) (i := i) (code := exitStatus (view f))
    h.entry.pc h.entry.regs.proc h.entry.regs.statusWord used active
  have plan := Scan.followKernel (sig := sig) (k := t) (SlotModel.kernelHandler hb.2.1)
    h.entry.machine.ready (h.kernel v) cert (.refl _)
  apply (plan.history.map (Q := fun q x y o =>
      SlotModel.FaultDispatch.OrphanScan.Occupied.KernelTick w e sig q x y o ∧ x.cpu.RIP ≠ 0x200cae)
    (fun _ _ _ _ _ hit => ⟨hit.1,hit.2.2⟩)).weaken
  rintro s u ⟨log,_,ready,seg,keep,data,_,y,⟨pc,regs,same⟩,mt⟩
  have fr := mt.mem
  rw [same] at fr
  have eq : u.cpu.GPR = y.regs := mt.regs
  refine ⟨log.map (fun _ _ _ _ _ tick => tick.1.physical.logged),ready,seg,keep,data,
    mt.pc.trans pc,?_,fr⟩
  rw [eq]
  exact (regs 4 (by decide) (by simp)).trans h.entry.sp

end Kernel.Proofs.Direct.ProcessFiles.Exec
