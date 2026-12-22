import Harness.Proofs.ScheduledExchange
import Harness.Proofs.LocalRun

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout X86Proofs
open _root_.JobChannel.Harness Harness.Spec.Runtime Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Low (Word Ordinary NoIssue)
open Low.Exchange (ExchangeResult ExchangeEntry Turn1Landed PeerUserGap UserSyscallSite
  scheduledPipeExchange contiguousPipeExchange)
open Low.Transfer (CopyContext BulkRow homeOf userAt writeComplete readComplete)
open Pipes (Tape Entry Frames Waits Single Window Changes Unrelated Checked
  Segment issued acquired coreBytes)
open Disclosure hiding sent
open JobChannel.Direct (counted distance)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def SingleTape (log : Tape) (n commit t : Nat) (evt : Pipes.Transfer) : Prop :=
  (∀ i, n ≤ i → i < t → i ≠ commit → log i = ⟨.idle, true⟩) ∧
  log commit = ⟨evt, true⟩

def ExchangeTape (log : Tape) (n0 pub retCut t2 : Nat) (d : Harness.Pipe) (data : List UInt8) : Prop :=
  (∀ i, n0 ≤ i → i < t2 → i ≠ pub → i ≠ retCut → log i = ⟨.idle, true⟩) ∧
  log pub = ⟨.send d data, true⟩ ∧
  log retCut = ⟨.take d data, true⟩

def WaitTape (log : Tape) (n t : Nat) : Prop :=
  ∀ i, n ≤ i → i < t → log i = ⟨.idle, true⟩

inductive CompiledSeries (r : KernelRun) (k : Nat) (log : Tape) : Nat → Prop where
  | start : CompiledSeries r k log 0
  | other {n : Nat} (prior : CompiledSeries r k log n)
      (step : Unrelated r (k+n))
      (row : log n = ⟨.idle, false⟩) :
      CompiledSeries r k log (n + 1)
  | pipeSegment {n t : Nat} {evt : Pipes.Transfer} (prior : CompiledSeries r k log n)
      (segment : Segment r k n t evt)
      (pad : ∀ i, n ≤ i → i < t → log i = ⟨.idle, true⟩)
      (commit : log t = ⟨evt, true⟩) :
      CompiledSeries r k log (t + 1)
  | wait {n t : Nat} (prior : CompiledSeries r k log n)
      (step : Frames r k n → Waits r k n t)
      (tape : WaitTape log n t) :
      CompiledSeries r k log t
  | single {n commit t : Nat} {evt : Pipes.Transfer} (prior : CompiledSeries r k log n)
      (step : Frames r k n → Single r k n commit t evt)
      (tape : SingleTape log n commit t evt) :
      CompiledSeries r k log t
  | exchange {n0 t1 n1 pub retCut t2 : Nat} {d : Harness.Pipe} {bufR : Word} {data : List UInt8}
      (prior : CompiledSeries r k log n0)
      (step : Frames r k n0 → ExchangeResult r k n0 t1 n1 pub retCut t2 d bufR data)
      (tape : ExchangeTape log n0 pub retCut t2 d data) :
      CompiledSeries r k log t2

theorem CompiledSeries.ofSeries {r : KernelRun} {k n : Nat} {log : Tape}
    (h : Pipes.Series r k log n) : CompiledSeries r k log n := by
  induction h with
  | start => exact .start
  | other _ step row ih => exact .other ih step row
  | step _ seg pad commit ih => exact .pipeSegment ih seg pad commit

theorem CompiledSeries.checked {r : KernelRun} {k n : Nat} {log : Tape}
    (h : CompiledSeries r k log n) (o : Ordinary r) (start : Open (r.state k).cpu.external) :
    Checked r k log n := by
  induction h with
  | start =>
    exact ⟨⟨start, fun _ lt => by omega⟩, fun _ lt => by omega, fun _ lt => by omega⟩
  | @other n _ step row ih =>
    obtain ⟨more, blank⟩ := step.check ih.frames
    refine ⟨more, ?_, ?_⟩
    · intro i hi
      by_cases e : i = n
      · subst i; rw [row]; exact blank
      · exact ih.effect _ (by omega)
    · intro i hi flag
      by_cases e : i = n
      · subst i; simp [row] at flag
      · exact ih.privateSteps _ (by omega) flag
  | @pipeSegment n t evt _ seg pad commit ih =>
    have run := seg.check o ih.frames
    refine ⟨run.frames, ?_, ?_⟩
    · intro i hi
      by_cases lt : i < n
      · exact ih.effect _ lt
      · by_cases eq : i = t
        · subst i; rw [commit]; exact run.effect
        · rw [pad i (by omega) (by omega)]
          exact (run.pending i (by omega) (by omega)).changes
    · intro i hi flag
      by_cases lt : i < n
      · exact ih.privateSteps _ lt flag
      · exact run.quiet i (by omega) (by omega)
  | @wait n t _ step tape ih =>
    have w := step ih.frames
    have le := w.order
    refine ⟨w.frames, ?_, ?_⟩
    · intro i hi
      by_cases lt : i < n
      · exact ih.effect _ lt
      · rw [tape i (by omega) hi]
        exact (w.idle i (by omega) hi).changes
    · intro i hi flag
      by_cases lt : i < n
      · exact ih.privateSteps _ lt flag
      · exact w.quiet i (by omega) hi
  | @single n commit t evt _ step tape ih =>
    have s := step ih.frames
    have hOrd := s.event.order
    have hTail := s.tail.order
    refine ⟨s.tail.frames, ?_, ?_⟩
    · intro i hi
      by_cases lt : i < n
      · exact ih.effect _ lt
      · by_cases eq : i = commit
        · subst i; rw [tape.2]; exact s.event.effect
        · rw [tape.1 i (by omega) hi eq]
          by_cases hpre : i < commit
          · exact (s.event.pending i (by omega) hpre).changes
          · exact (s.tail.idle i (by omega) hi).changes
    · intro i hi flag
      by_cases lt : i < n
      · exact ih.privateSteps _ lt flag
      · by_cases hle : i ≤ commit
        · exact s.event.quiet i (by omega) hle
        · exact s.tail.quiet i (by omega) hi
  | @exchange n0 t1 n1 pub retCut t2 d bufR data _ step tape ih =>
    have ex := step ih.frames
    obtain ⟨h1, h2, h3, h4, h5⟩ := ex.cuts
    refine ⟨ex.window.frames, ?_, ?_⟩
    · intro i hi
      by_cases lt : i < n0
      · exact ih.effect _ lt
      · have eff := ex.stepEffect i (by omega) hi
        by_cases hp : i = pub
        · subst i; rw [tape.2.1]; simpa only [↓reduceIte] using eff
        · by_cases hr : i = retCut
          · subst i; rw [tape.2.2]; simpa only [hp, ↓reduceIte] using eff
          · rw [tape.1 i (by omega) hi hp hr]; simpa only [hp, hr, ↓reduceIte] using eff
    · intro i hi flag
      by_cases lt : i < n0
      · exact ih.privateSteps _ lt flag
      · exact ex.quiet (k + i) (by omega) (by omega)

theorem CompiledSeries.ofWriteComplete {r : KernelRun} {k n : Nat} {log : Tape}
    {root ret buf asked : Word} {d : Harness.Pipe} {live : Startup.Window.Present}
    {data : List UInt8}
    (prior : CompiledSeries r k log n) (o : Ordinary r)
    (h : Low.Syscall r (k+n) root ret d true buf asked)
    (win : Frames r k n → Window r k n d)
    (route : Low.decision r (k+n) d true asked = .copy data.length)
    (map : Low.Direct.Mapped r (k+n) root)
    (words : BulkRow (Pipes.actor d true) (r.state (k+n)).cpu.external)
    (sparse : Startup.Window.Sparse (homeOf (Pipes.actor d true)) live (r.state (k+n)).cpu.external)
    (span : Startup.Window.Span live buf.toNat data.length)
    (src : Pipes.HoldsBytes (r.state (k+n)).cpu.external (userAt (homeOf (Pipes.actor d true)) buf) data)
    (tape : SingleTape log n
      (Low.logSend (Low.afterWrite n (Low.Transfer.copyCost buf data.length)) data.length)
      (Low.logSend (Low.afterWrite n (Low.Transfer.copyCost buf data.length)) data.length + 6)
      (.send d data)) :
    CompiledSeries r k log
      (Low.logSend (Low.afterWrite n (Low.Transfer.copyCost buf data.length)) data.length + 6) :=
  prior.single (fun fr => (writeComplete h o (win fr) route map words sparse span src).2.2.single o) tape

theorem CompiledSeries.ofReadComplete {r : KernelRun} {k n len : Nat} {log : Tape}
    {root ret buf asked : Word} {d : Harness.Pipe} {live : Startup.Window.Present}
    (prior : CompiledSeries r k log n) (o : Ordinary r)
    (h : Low.Syscall r (k+n) root ret d false buf asked)
    (win : Frames r k n → Window r k n d)
    (route : Low.decision r (k+n) d false asked = .copy len)
    (ctx : CopyContext r (k+n) root (Pipes.actor d false) live buf len)
    (tape : SingleTape log n
      (Low.afterRead n (Low.Transfer.checkCost buf len) (Low.Transfer.copyCost buf len) len + 7)
      (Low.afterRead n (Low.Transfer.checkCost buf len) (Low.Transfer.copyCost buf len) len + 19)
      (.take d ((Pipes.current r k n d).peek len))) :
    CompiledSeries r k log
      (Low.afterRead n (Low.Transfer.checkCost buf len) (Low.Transfer.copyCost buf len) len + 19) :=
  prior.single (fun fr => (readComplete h o (win fr) route ctx).2.2.2.single o) tape

structure CompiledRun (x : Session) (log : Tape) : Prop where
  ordinary : Ordinary x.run
  first : First cuts x.run x.start x.outcome
  steps : CompiledSeries x.run x.start log x.steps
  service : ServiceSteps x.run x.start x.steps x.edition x.trace log

variable {ρ σ : Type} {tls : Engine ρ AppInput} {drv : Device.Driver σ}
  {z : ρ} {n k : Nat} {x : Session} {zs : List ρ} {log : Tape}

theorem CompiledRun.checked (h : CompiledRun x log) : Checked x.run x.start log x.steps :=
  h.steps.checked h.ordinary (Page.atEntry h.first).ready

theorem CompiledRun.boundary (h : CompiledRun x log) : Boundary x :=
  ⟨h.first, h.service.client h.checked⟩

theorem CompiledRun.trial (h : CompiledRun x log)
    (inputs : Device.Inputs drv x.run x.start x.steps log (Privacy.pulses tls z x.tape)) :
    Trial drv tls z x :=
  ⟨h.boundary, inputs.controlled h.ordinary.booted h.checked⟩

theorem CompiledRun.ingress (h : CompiledRun x log)
    (image : x.run.world.elfController = Controller.Built.image x.edition) :
    ∃ prelude, (∃ t, JobChannel.Gate.Steps (Core.start x.run x.start x.edition) t prelude) ∧
      (Core.Replay x.run x.start x.steps x.edition prelude log →
        ∀ server, Authenticated x.trace.receipts server → Integrity x server) := by
  obtain ⟨prelude, started, claim⟩ := ingressIntegrity image h.boundary
  refine ⟨prelude, started, ?_⟩
  intro replay server peer
  exact claim server ⟨h.checked.frames.keep, replay.project h.checked, peer⟩

variable {f g : ρ → Session}

private theorem idle_core (e : Harness.Pipe) : Pipes.Transfer.idle.core e = [] := by
  cases e <;> rfl

private theorem send_core_of_read (d e : Harness.Pipe) (data : List UInt8) (hd : d.writes = false) :
    (Pipes.Transfer.send d data).core e = [] := by
  cases d <;> cases e <;> simp_all [Pipe.writes, Pipes.Transfer.core, Pipes.Transfer.out, Pipes.Transfer.incoming]

private theorem take_core_of_write (d e : Harness.Pipe) (data : List UInt8) (hd : d.writes = true) :
    (Pipes.Transfer.take d data).core e = [] := by
  cases d <;> cases e <;> simp_all [Pipe.writes, Pipes.Transfer.core, Pipes.Transfer.out, Pipes.Transfer.incoming]

theorem exchangeContact {r : KernelRun} {k n0 t1 n1 pub retCut t2 : Nat}
    {d : Harness.Pipe} {bufR : Word} {data : List UInt8} {log : Tape}
    (ex : ExchangeResult r k n0 t1 n1 pub retCut t2 d bufR data)
    (tape : ExchangeTape log n0 pub retCut t2 d data) :
    Core.Contact log n0 t2 d data := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ex.cuts
  cases hw : d.writes with
  | true =>
    refine Core.Contact.one (t := pub) ⟨by omega, ?_⟩ ?_ ⟨by omega, ?_⟩
    · intro i hlo hhi e
      rw [tape.1 i hlo (by omega) (by omega) (by omega)]
      exact idle_core e
    · rw [tape.2.1]; simp [Core.packet, hw]
    · intro i hlo hhi e
      by_cases hr : i = retCut
      · subst i; rw [tape.2.2]; exact take_core_of_write d e data hw
      · rw [tape.1 i (by omega) hhi (by omega) hr]; exact idle_core e
  | false =>
    refine Core.Contact.one (t := retCut) ⟨by omega, ?_⟩ ?_ ⟨by omega, ?_⟩
    · intro i hlo hhi e
      by_cases hp : i = pub
      · subst i; rw [tape.2.1]; exact send_core_of_read d e data hw
      · rw [tape.1 i hlo (by omega) hp (by omega)]; exact idle_core e
    · rw [tape.2.2]; simp [Core.packet, hw]
    · intro i hlo hhi e
      rw [tape.1 i (by omega) hhi (by omega) (by omega)]
      exact idle_core e

theorem exchangeBatch {r : KernelRun} {k n0 t1 n1 pub retCut t2 : Nat}
    {d : Harness.Pipe} {bufR : Word} {data : List UInt8} {log : Tape}
    (ex : ExchangeResult r k n0 t1 n1 pub retCut t2 d bufR data)
    (tape : ExchangeTape log n0 pub retCut t2 d data) :
    Core.Batch log n0 t2 d data :=
  (exchangeContact ex tape).batch

theorem singleContact {r : KernelRun} {k n commit t : Nat}
    {d : Harness.Pipe} {data : List UInt8} {log : Tape}
    (sing : Single r k n commit t (Core.packet d data))
    (tape : SingleTape log n commit t (Core.packet d data)) :
    Core.Contact log n t d data := by
  have h1 := sing.event.order
  have h2 := sing.tail.order
  refine Core.Contact.one (t := commit) ⟨h1, ?_⟩ ?_ ⟨h2, ?_⟩
  · intro i hlo hhi e
    rw [tape.1 i hlo (by omega) (by omega)]
    exact idle_core e
  · exact congrArg Entry.event tape.2
  · intro i hlo hhi e
    rw [tape.1 i (by omega) hhi (by omega)]
    exact idle_core e

theorem waitUnobserved {n t : Nat} {log : Tape} (le : n ≤ t) (tape : WaitTape log n t) :
    Core.Unobserved log n t :=
  ⟨le, fun i hlo hhi e => by rw [tape i hlo hhi]; exact idle_core e⟩

theorem peerSingleUnobserved {r : KernelRun} {k n commit t : Nat}
    {d : Harness.Pipe} {data : List UInt8} {log : Tape}
    (sing : Single r k n commit t (if d.writes then .take d data else .send d data))
    (tape : SingleTape log n commit t (if d.writes then .take d data else .send d data)) :
    Core.Unobserved log n t := by
  have h1 := sing.event.order
  have h2 := sing.tail.order
  refine ⟨by omega, fun i hlo hhi e => ?_⟩
  by_cases hc : i = commit
  · subst i
    rw [tape.2]
    cases hw : d.writes
    · simpa [hw] using send_core_of_read d e data hw
    · simpa [hw] using take_core_of_write d e data hw
  · rw [tape.1 i hlo hhi hc]
    exact idle_core e

private theorem actor_read_eq_two {d : Harness.Pipe} (hrd : d.writes = false) :
    Pipes.actor d false = 2 := by
  cases d <;> simp_all [Pipe.writes, Pipes.actor]

private theorem homeOf_two_eq_core : homeOf 2 = Core.home := by
  rfl

private theorem fd_read_eq_pipe {d : Harness.Pipe} (hrd : d.writes = false) :
    (Pipes.fd d false).val = d.fd := by
  cases d <;> simp_all [Pipe.writes, Pipes.fd, Harness.Pipe.fd]

theorem exchangeRegsKept {r : KernelRun} {k n0 t1 n1 pub retCut t2 : Nat}
    {d : Harness.Pipe} {bufR : Word} {data : List UInt8}
    (ex : ExchangeResult r k n0 t1 n1 pub retCut t2 d bufR data) :
    ∀ j : BitVec 5, j.toNat < 16 → j ≠ 0 → j ≠ 1 → j ≠ 11 →
      Low.reg (Low.stage r (k+t2)) j = Low.reg (Low.stage r (k+n0)) j := by
  intro j hj h0 h1 h11
  have hval : j.toNat = 2 ∨ j.toNat = 3 ∨ j.toNat = 4 ∨ j.toNat = 5 ∨ j.toNat = 6 ∨
      j.toNat = 7 ∨ j.toNat = 8 ∨ j.toNat = 9 ∨ j.toNat = 10 ∨ j.toNat = 12 ∨
      j.toNat = 13 ∨ j.toNat = 14 ∨ j.toNat = 15 := by
    have n0 : j.toNat ≠ 0 := fun e => h0 (BitVec.eq_of_toNat_eq e)
    have n1 : j.toNat ≠ 1 := fun e => h1 (BitVec.eq_of_toNat_eq e)
    have n11 : j.toNat ≠ 11 := fun e => h11 (BitVec.eq_of_toNat_eq e)
    omega
  rcases hval with h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [show j = 2 from BitVec.eq_of_toNat_eq h]; exact ex.rdx
  · rw [show j = 3 from BitVec.eq_of_toNat_eq h]; exact ex.rbx
  · rw [show j = 4 from BitVec.eq_of_toNat_eq h]; exact ex.rsp
  · rw [show j = 5 from BitVec.eq_of_toNat_eq h]; exact ex.rbp
  · rw [show j = 6 from BitVec.eq_of_toNat_eq h]; exact ex.rsi
  · rw [show j = 7 from BitVec.eq_of_toNat_eq h]; exact ex.rdi
  · rw [show j = 8 from BitVec.eq_of_toNat_eq h]; exact ex.r8
  · rw [show j = 9 from BitVec.eq_of_toNat_eq h]; exact ex.r9
  · rw [show j = 10 from BitVec.eq_of_toNat_eq h]; exact ex.r10
  · rw [show j = 12 from BitVec.eq_of_toNat_eq h]; exact ex.r12
  · rw [show j = 13 from BitVec.eq_of_toNat_eq h]; exact ex.r13
  · rw [show j = 14 from BitVec.eq_of_toNat_eq h]; exact ex.r14
  · rw [show j = 15 from BitVec.eq_of_toNat_eq h]; exact ex.r15

private theorem copied_of_num {s : Core.CPU} {n : Nat}
    (pos : 0 < n) (cap : n ≤ 4096) (fit : n ≤ (JobChannel.Gate.gpr s 2).toNat) :
    JobChannel.CoreTransfer.copied s (Low.num n) = n := by
  unfold JobChannel.CoreTransfer.copied Low.num
  have h1 : (BitVec.ofNat 64 n).toInt = (n : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    have hlt : (BitVec.ofNat 64 n).toNat = n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hlt]
    rw [ite_eq_left (by omega)]
  rw [h1]
  rw [ite_eq_left ⟨by omega, by simpa using fit⟩]
  rfl

theorem exchangeCoreReturn {r : KernelRun} {k n0 t1 n1 pub retCut t2 : Nat}
    {d : Harness.Pipe} {bufR : Word} {data : List UInt8} {log : Tape}
    {s t : Core.CPU}
    (hrd : d.writes = false)
    (ex : ExchangeResult r k n0 t1 n1 pub retCut t2 d bufR data)
    (tape : ExchangeTape log n0 pub retCut t2 d data)
    (spanS : Startup.Window.Span JobChannel.Controller.Slot2.pages bufR.toNat data.length)
    (regsS : ∀ j : BitVec 5, j.toNat < 16 → JobChannel.Gate.gpr s j = Low.reg (Low.stage r (k+n0)) j)
    (regsT : ∀ j : BitVec 5, j.toNat < 16 → JobChannel.Gate.gpr t j = Low.reg (Low.stage r (k+t2)) j)
    (ramS : s.external = Startup.Window.virtual Core.home JobChannel.Controller.Slot2.pages (Low.Sched.M r (k+n0)))
    (ramT : t.external = Startup.Window.virtual Core.home JobChannel.Controller.Slot2.pages (Low.Sched.M r (k+t2)))
    (reqFd : Low.reg (Low.stage r (k+n0)) 7 = Low.num (Pipes.fd d false).val)
    (reqBuf : Low.reg (Low.stage r (k+n0)) 6 = bufR)
    (reqFit : data.length ≤ (Low.reg (Low.stage r (k+n0)) 2).toNat)
    (reqCap : (Low.reg (Low.stage r (k+n0)) 2).toNat ≤ Harness.chunkMax)
    (hereT : JobChannel.CoreTransfer.Here t (JobChannel.CoreTransfer.sysOff d + 2))
    (hiRegs : ∀ j : BitVec 5, 16 ≤ j.toNat → JobChannel.Gate.gpr t j = JobChannel.Gate.gpr s j) :
    Core.Return d s t (Low.num data.length) data ∧
    Core.Contact log n0 t2 d data := by
  have hAct : Pipes.actor d false = 2 := actor_read_eq_two hrd
  have hHome : homeOf (Pipes.actor d false) = Core.home := by rw [hAct]; exact homeOf_two_eq_core
  have hBufS : JobChannel.Gate.gpr s 6 = bufR := (regsS 6 (by decide)).trans reqBuf
  have hCntS : (JobChannel.Gate.gpr s 2).toNat = (Low.reg (Low.stage r (k+n0)) 2).toNat :=
    congrArg BitVec.toNat (regsS 2 (by decide))
  have hResumes : JobChannel.CoreTransfer.Resumes d s t (Low.num data.length) := by
    refine ⟨hereT, (regsT 0 (by decide)).trans ex.rax, ?_⟩
    intro j hj
    by_cases hlt : j.toNat < 16
    · rw [regsT j hlt, regsS j hlt]
      apply exchangeRegsKept ex j hlt
      · intro e; apply hj; simp [e]
      · intro e; apply hj; simp [e]
      · intro e; apply hj; simp [e]
    · exact hiRegs j (by omega)
  have hResBytes : JobChannel.CoreTransfer.Resident t.external (JobChannel.Gate.gpr s 6) data := by
    rw [hBufS, ramT]
    intro i hi
    have hmap := Startup.Window.reaches_byte Core.home spanS hi
    unfold JobChannel.CoreTransfer.bump
    rw [Harness.Proofs.KernelSupport.LifterPaging.mapped_read _ hmap]
    have hdel := (ex.delivered i hi).2
    simpa only [←hHome, userAt, Low.num] using hdel
  have hOther : ∀ x : Word, x.toNat < (JobChannel.Gate.gpr s 6).toNat ∨
      (JobChannel.Gate.gpr s 6).toNat + data.length ≤ x.toNat →
      X86.Machine.PhysicalMemory.read t.external x = X86.Machine.PhysicalMemory.read s.external x := by
    intro x hout
    rw [hBufS] at hout
    rw [ramT, ramS]
    cases htr : (Startup.Window.view Core.home JobChannel.Controller.Slot2.pages).vaToPa x with
    | none => simp [X86.Machine.PhysicalMemory.read, htr]
    | some pa =>
      rw [Harness.Proofs.KernelSupport.LifterPaging.mapped_read _ htr, Harness.Proofs.KernelSupport.LifterPaging.mapped_read _ htr]
      obtain ⟨hxm, hpaEq⟩ := Startup.Window.translates.mp htr
      have hpaNat : pa.toNat = Core.home.data * 4096 + (x.toNat - Startup.Window.startVA) := by
        rw [←hpaEq]; exact Low.Transfer.userNat Core.home hxm
      have hbase : Core.home.data * 4096 = (c6iMetalLayout.slotBase 2).toNat :=
        (Low.Transfer.layouts 2).2.2.2.1
      have hcap := (Low.Transfer.layouts 2).2.2.2.2.2.1
      have hlo := hxm.1
      have hhi := hxm.2.1
      unfold Startup.Window.extent at hcap hhi
      rw [←hAct] at hbase hcap
      apply ex.readerRamOutside
      · omega
      · omega
      · intro j hj heq
        have hreach := Startup.Window.reaches_byte Core.home spanS hj
        have htr' : (Startup.Window.view Core.home JobChannel.Controller.Slot2.pages).vaToPa x =
            some (Startup.Window.base Core.home bufR.toNat + BitVec.ofNat 64 j) := by
          rw [htr, heq]
          simp only [Low.Transfer.userByte, userAt, Low.num, hHome]
        have hxEq : bufR + BitVec.ofNat 64 j = x :=
          Startup.Window.unique_byte hreach htr'
        have hNat := congrArg BitVec.toNat hxEq
        rw [show (bufR + BitVec.ofNat 64 j).toNat = bufR.toNat + j from
          Startup.Window.advanced spanS (by omega)] at hNat
        omega
  have hChange : JobChannel.Broker.Linked.Binary.Change s t
      (JobChannel.Gate.gpr s 6).toNat ((JobChannel.Gate.gpr s 6).toNat + data.length) := by
    refine ⟨?_, hOther⟩
    intro ty a n hAcc
    refine ⟨hAcc.1, fun i hi => ?_⟩
    let u := a + BitVec.ofNat 64 i
    by_cases hin : (JobChannel.Gate.gpr s 6).toNat ≤ u.toNat ∧ u.toNat < (JobChannel.Gate.gpr s 6).toNat + data.length
    · have hidx : u.toNat - (JobChannel.Gate.gpr s 6).toNat < data.length := by omega
      have huEq : JobChannel.CoreTransfer.bump (JobChannel.Gate.gpr s 6) (u.toNat - (JobChannel.Gate.gpr s 6).toNat) = u := by
        apply BitVec.eq_of_toNat_eq
        rw [hBufS] at hin hidx ⊢
        rw [Startup.Window.advanced spanS (by omega)]
        omega
      have hbyte := hResBytes (u.toNat - (JobChannel.Gate.gpr s 6).toNat) hidx
      rw [huEq] at hbyte
      change (X86.Machine.PhysicalMemory.read t.external u).isSome = true
      rw [hbyte]; rfl
    · change (X86.Machine.PhysicalMemory.read t.external u).isSome = true
      rw [hOther u (by omega)]
      exact hAcc.2 i hi
  have hRB : JobChannel.Controller.Inbox.ReadBack d s t (Low.num data.length) data :=
    ⟨hResumes, (copied_of_num ex.posLen ex.capLen (by rw [hCntS]; exact reqFit)).symm, hResBytes, hChange⟩
  have hAcc : Core.Accept d s data := ⟨fun _ => by
    have hfd : (JobChannel.Gate.gpr s 7).toNat = d.fd := by
      rw [regsS 7 (by decide), reqFd, ←fd_read_eq_pipe hrd]
      unfold Low.num
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by cases d <;> decide)]
    exact ⟨hfd, by rw [hCntS]; exact reqFit, by rw [hCntS]; exact reqCap⟩⟩
  exact ⟨Core.Return.take hrd hRB hAcc, exchangeContact ex tape⟩

end JobChannel.HTTPS.Agent
