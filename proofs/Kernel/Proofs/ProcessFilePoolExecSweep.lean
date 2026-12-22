import Kernel.Proofs.ProcessFilePoolJoint
import Kernel.Proofs.ProcessFilePoolSweep
import Kernel.Proofs.ProcessOutExecImageAlong

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool.ExecSweep
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry.PC
open Direct.ProcessRun (entryAddr)
open Direct.FsRun (poolWords pool_size)
open SlotModel.FsRecovery.Close
open SlotModel.ProcessRun.Family
open ProcessOutside.Exec (WithRam retained imageMemory sweepMemory_eq pushPlan SweepTick)
open ProcessFiles (inodeInput)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i : Fin 16} {x : View} {s dest : Addr} {words : Nat} {U : Fin 4 → Prop}

omit [Kernel.Proofs.NetworkConfig] in
private theorem journalSubset {m : Ram} (p : Addr)
    (h : Reap.ReleaseP U p ∨ Registry.fileBytes p ∨ retained m p) :
    ProcessOutside.Exec.Stack.kept p := by
  rcases h with (rel | pas) | file | ino
  · exact .inl (.inl (ReleaseP.kept rel))
  · exact .inl (.inr pas)
  · exact .inl (.inl (.inr file))
  exact .inr ino.area

omit [Kernel.Proofs.NetworkConfig] in
private theorem liveSubset {Q : View → Prop} (p : Addr)
    (h : ProcessOutside.Release.Live.Kept (Reap.ReleaseP U) Q p) :
    ProcessOutside.Exec.Stack.kept p := by
  rcases h with (rel | pas) | ⟨u,_,extra⟩
  · exact .inl (.inl (ReleaseP.kept rel))
  · exact .inl (.inr pas)
  exact .inr (ProcessOutside.Release.Live.area extra)

omit [Kernel.Proofs.NetworkConfig] in
private theorem splitSweep (peer : i ≠ 1) (sweep : ProcessOutside.Release.Live.ExecSweep)
    (put : ProcessOutside.Release.Live.Put) (sample : Sample)
    (v : Valid words x.ram) (hw : words ≤ 0x40000) (st : Room s 72)
    (low : dest.toNat < 2^30) (pc : x.pc = startPc true)
    (sp : x.regs[4] = s) (arg : x.regs[7] = Transport.proc KernelLinkMap.pinned i)
    (ret : memLoad x.ram s 64 = dest)
    (keep : ∀ q, U q → UsedAt (output x true s i) q) :
    let E := retained (output x true s i)
    Avoid.Bare (fun p => Reap.ReleaseP U p ∨ Registry.fileBytes p ∨ E p) 1 x
      (fun a => Tracked (Reap.ReleaseP U) Avoid.OtherSite (afterExecPush x s i) a
        (Exit x true s dest i words) ∧
        Avoid.OtherCert (fun p => Reap.ReleaseP U p ∨ E p) (afterExecPush x s i) a
          (Exit x true s dest i words)) := by
  dsimp only
  apply ((ProcessOutside.Exec.Stack.enter pc arg sp st).mono
    (journalSubset (U := U) (m := output x true s i))).weaken
  intro a tail
  constructor
  · unfold afterExecPush
    apply (Tracked.journal (U := U) (tail.mono fun _ hp => .inl hp)).bind
    intro y h
    have good : Valid words y.ram := by rw [h.ram]; exact v.save st _ _ _
    have run := SlotModel.FsRecovery.Close.Pool.sweepAvoid (execOnly := true) (U := U)
      (words := words) peer good hw h.sp st.loop h.bp h.pc h.ptr h.idx
      (by rw [h.ram]; exact keep) 32 (by decide)
    rw [h.ram] at run
    exact run.bind fun _ step => Tracked.journal (U := U)
      (ReapJournal.Checked.SlotModel.FsRecovery.Close.finish st ret low h step)
  have post : ProcessOutside.Release.Live.Cert (Reap.ReleaseP U) Avoid.OtherSite
      (afterExecPush x s i) a (Exit x true s dest i words) := by
    unfold afterExecPush
    have first : ProcessOutside.Release.Live.Cert (Reap.ReleaseP U) Avoid.OtherSite 6 a
        (Entered x true i s) := fun _ _ => tail.mono liveSubset
    apply first.bind
    intro y h
    have good : Valid words y.ram := by rw [h.ram]; exact v.save st _ _ _
    have run := sweep (U := U) (words := words) good hw h.sp st.loop h.bp h.pc h.ptr h.idx
      (by rw [h.ram]; exact keep) 32 (by decide)
    rw [h.ram] at run
    exact run.bind fun _ step _ _ =>
      (ProcessOutside.Exec.Stack.Checked.SlotModel.FsRecovery.Close.finish st ret low h step).mono
        liveSubset
  apply (post put sample).mono
  rintro p (hp | ⟨u,live,hp⟩)
  · exact .inl hp
  exact .inr ⟨u,fun z hz => by rw [hz.ram]; exact live,hp⟩

open SlotModel (KernelHandler Ready KernelState DataKept)

abbrev FileSweeps (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (i : Fin 16)
    (x : View) (R : Ram → Ram → Prop) : Prop :=
  ∀ {k b y}, SweepAt i x y → Direct.FsRun.RuntimeTables w x.ram →
    KernelHandler w e sig → Ready w e b → KernelState b → Matches y (view b) →
    Resume.PlanCost e sig
      (WithRam R (ExecSweepTick i (UsedAt (output y true 0x123fe98 i)) w e sig))
      (cost y true 0x123fe98 i) k b
      (fun _ c => Ready w e c ∧ KernelState c ∧ SlotModel.Kept b c ∧ DataKept b c ∧
        c.cpu.MXCSR = b.cpu.MXCSR ∧ ∃ z, Exit y true 0x123fe98 0x201c26 i poolWords z ∧
          Matches z (view c))

theorem sweeps (peer : i ≠ 1) (sweep : ProcessOutside.Release.Live.ExecSweep)
    (put : ProcessOutside.Release.Live.Put) :
    FileSweeps w e sig i x (fun m r => ReleaseStep m r ∧ Frame (retained (imageMemory i x)) m r) := by
  intro k b y call tables handler h seg mt
  let pipes := UsedAt (output y true 0x123fe98 i)
  let sample : Sample := ⟨b.cpu.oracle,0⟩
  have parts := splitSweep (U := pipes) (dest := 0x201c26) peer sweep put sample
    (runtime_valid (call.tables tables)) (Nat.le_of_lt pool_size.2.2)
    execSweepRoom (by decide) call.pc call.sp call.arg
    (by rw [call.ram]; exact word64_at _ _ _) (fun _ u => u)
  have arg : regRdi b.cpu = entryAddr i := by
    change (view b).regs[7] = entryAddr i
    rw [mt.regs]
    exact call.arg
  have pcB : b.cpu.RIP = KernelLinkMap.pinned.execCloexecPc := by
    change (view b).pc = _
    rw [mt.pc,call.pc]
    decide
  have count : 1 + afterExecPush y 0x123fe98 i = cost y true 0x123fe98 i := by
    unfold afterExecPush cost
    rw [← Nat.add_assoc]
  rw [← count,← sweepMemory_eq call]
  let E := retained (output y true 0x123fe98 i)
  have input : ∀ p, Registry.fileBytes p ∨ E p → Inputs p := fun _ hp =>
    hp.elim (fun f => Journal.kept_input (.inr f)) fun g => inodeInput g.area
  have first := pushPlan (k := k) (U := pipes) input handler h seg arg pcB parts mt
  apply (first.map (Q := WithRam (fun m r => ReleaseStep m r ∧ Frame E m r)
    (ExecSweepTick i pipes w e sig)) (fun _ _ _ _ _ tick =>
      ⟨⟨tick.1.mono (fun _ hp => .inl (.inl hp)),tick.2.2⟩,
        .files (tick.1.frame.mono fun _ hp => .inr (.inl hp)),
        tick.1.frame.mono fun _ hp => .inr (.inr hp)⟩)).bind
  rintro j d ⟨ready,kernel,kept,data,mx,v,⟨steps,frames⟩,mv⟩
  have tail := Tracked.joint (i := j) inpS
    (ProcessOutside.Exec.sweepInput (U := pipes) (E := E) fun _ hp => inodeInput hp.area)
    handler ready kernel steps mv frames mv
  apply (tail.map (Q := WithRam (fun m r => ReleaseStep m r ∧ Frame E m r)
    (ExecSweepTick i pipes w e sig)) (fun _ _ _ _ _ tick =>
      ⟨⟨tick.1.1.1.1.mono (fun _ hp => .inl hp),fun pc => (tick.1.1.1.2 pc).elim⟩,
        tick.1.2,tick.2.mono fun _ hp => .inr hp⟩)).weaken
  rintro _ _ ⟨post,sc,kept',data',mx',fin⟩
  exact ⟨post,sc,kept.trans kept',data.trans data',mx'.trans mx,fin⟩

end Kernel.Proofs.Direct.ProcessFilePool.ExecSweep
