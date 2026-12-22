import Kernel.Proofs.FamilyVmRxCopyRing
import Kernel.Proofs.RunIngressRx

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.Platform Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
set_option autoImplicit false

variable {e : PlatformEnv} {sig : SignalSchedule} {b x : PlatformState} {k h : Nat}
  {live S : List RxCompletion} {c : RxCompletion} {t : BusCpu}

theorem TickKeeps.midFree (a : Scheduled e sig b k x) (bus : BusStep e (raiseSignal (sig k) x) t)
    (tk : TickKeeps e sig b k h live S x t) (used : c ∈ S) :
    ¬ Kernel.Proofs.Checked.RxBufferPostedMidStep e (raiseSignal (sig k) x) c.id := by
  rw [RunIngress.posted_iff bus,(raised_fields (sig k) x).1,(raised_fields (sig k) x).2.2.1,a.index]
  obtain ⟨_,ring,keep⟩ := tk.1
  have free := ring.no_reuse (keep.mem used)
  intro hit
  exact Bool.false_ne_true (free.symm.trans hit)

end Kernel.Proofs.Direct.RunService

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.Platform Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open scoped Service
open Service.Shadow (Upon)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

openEnaInternals

section run
variable {e : PlatformEnv} {sig : SignalSchedule} {b x : PlatformState} {k h : Nat}
  {live S : List RxCompletion} {c : RxCompletion} {t : BusCpu} {v : BitVec 32}

theorem written_async (a : Scheduled e sig b k x)
    (w : Written (Kernel.Proofs.Checked.Ena.deliverAsyncRx x.nic.cfg
        (applyBar0Writes x.nic.cfg x.nic.dev t.external.ram (e.nicInput k)).nic
        (applyBar0Writes x.nic.cfg x.nic.dev t.external.ram (e.nicInput k)).ram
        (e.rxFrames k) (e.nicInput k)).journalRev c) :
    Written (RxPost.asyncStep e (raiseSignal (sig k) x) t).journal c := by
  show Written (Kernel.Proofs.Checked.Ena.deliverAsyncRx (raiseSignal (sig k) x).nic.cfg
    ((raiseSignal (sig k) x).nic.checkedAfterInstruction t.external.ram
      (e.nicInput (raiseSignal (sig k) x).stepNum)).nic.dev
    ((raiseSignal (sig k) x).nic.checkedAfterInstruction t.external.ram
      (e.nicInput (raiseSignal (sig k) x).stepNum)).ram
    (e.rxFrames (raiseSignal (sig k) x).stepNum) (e.nicInput (raiseSignal (sig k) x).stepNum)).journal c
  rw [(raised_fields (sig k) x).1,(raised_fields (sig k) x).2.2.1,a.index]
  exact w.mono fun q hq => List.mem_reverse.mpr hq

end run

end Kernel.Proofs.Direct.RunService

namespace Kernel.Proofs.Direct.RunIngress.RxCopy
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {e : PlatformEnv} {sig : SignalSchedule} {b x y z : PlatformState}
  {k h h' r j v u0 s0 : Nat} {o : StepObs} {live live' S : List RxCompletion}
  {c pkt : RxCompletion} {cap : Addr} {f : ByteArray} {t : BusCpu}

def HeadRepost (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (k : Nat)
    (x y : PlatformState) : Prop :=
  ∃ (t : BusCpu) (v : BitVec 32) (h : Nat) (c : RxCompletion) (live : List RxCompletion),
    BusStep e (raiseSignal (sig k) x) t ∧ y = (complete e (raiseSignal (sig k) x) t).1 ∧
    t.external.ram = NicBar.store x.cpu.external Reg.rxSqDb v ∧ v.toNat = (h+33)%65536 ∧
    RunService.Posted x.cpu.external (h+32) c.id ∧ RunService.Running e sig b k h (c :: live) x

def RingTick (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) : Check :=
  fun k x y o => Edge e sig k x y o ∧ (RunService.Preserves e sig k x y o ∨ HeadRepost e sig b k x y)

def Free (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (id j v : Nat) : Prop :=
  (∀ u, j < u → u ≤ v → ¬ RxBufferPosted (traceWith e sig b u).nic id) ∧
  (∀ u, j < u → u < v → ¬ Kernel.Proofs.Checked.RxBufferPostedMidStep e (steppedWith e sig b u) id)

theorem span_le {P : Check} {i : Nat} (path : Span e sig P i x j y) : i ≤ j := by
  induction path with
  | zero => exact Nat.le_refl _
  | snoc _ _ _ ih => exact Nat.le_succ_of_le ih

theorem ordered_rank : ∀ {h : Nat} {L : List RxCompletion}, RunService.Ordered h L → h ≤ r →
    r < h + L.length → ∃ c ∈ L, c.producer = r := by
  intro h L o lo hi
  induction L generalizing h with
  | nil => simp at hi; omega
  | cons a as ih =>
    by_cases eq : h = r
    · exact ⟨a,List.mem_cons_self,o.first.trans eq⟩
    · obtain ⟨d,hd,pd⟩ := ih o.rest (by omega) (by simp at hi; omega)
      exact ⟨d,List.mem_cons_of_mem _ hd,pd⟩

theorem ordered_ge : ∀ {h : Nat} {L : List RxCompletion}, RunService.Ordered h L →
    ∀ c ∈ L, h ≤ c.producer := by
  intro h L o
  induction L generalizing h with
  | nil => intro c hc; contradiction
  | cons a as ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact Nat.le_of_eq o.first.symm
    · exact Nat.le_of_succ_le (ih o.rest c hc)

theorem ordered_head {a : RxCompletion} {L : List RxCompletion}
    (o : RunService.Ordered h (a :: L)) (hc : c ∈ a :: L) (rank : c.producer = h) : c = a := by
  rcases List.mem_cons.mp hc with eq | rest
  · exact eq
  · have := ordered_ge o.rest c rest
    omega

theorem running_same {L L' : List RxCompletion}
    (a : RunService.Running e sig b k h L x) (a' : RunService.Running e sig b k h' L' x) :
    h = h' ∧ L.length = L'.length := by
  have q := Option.some.inj (a.ring.queue.symm.trans a'.ring.queue)
  have e1 := congrArg IoQueue.posted q
  have e2 := congrArg IoQueue.head q
  simp only [RunService.queueState] at e1 e2
  omega

theorem descriptor_same {m : Ram} {p : Nat} {c' : RxCompletion}
    (d : RunService.Descriptor m p c) (d' : RunService.Descriptor m p c')
    (hc : c.id < 32) (hc' : c'.id < 32) : c.id = c'.id := by
  have u := d.request.u16.symm.trans d'.request.u16
  have n := congrArg UInt16.toNat u
  first
    | (simp only [Nat.toUInt16_eq] at n; omega)
    | (simp at n; omega)
    | (simp [Nat.toUInt16] at n; omega)

def RingFrom (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (k : Nat)
    (x : PlatformState) : Prop :=
  ∃ s0 x0 h0 live0, RunService.Running e sig b s0 h0 live0 x0 ∧
    RunService.produced e sig b (s0 - 1) = 0 ∧ Span e sig (RingTick e sig b) s0 x0 k x

def Arrived (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (j : Nat)
    (c : RxCompletion) : Prop :=
  ∃ x t, traceWith e sig b j = x ∧ x.stepNum = j ∧ BusStep e (raiseSignal (sig j) x) t ∧
    obsWith e sig b j = (complete e (raiseSignal (sig j) x) t).2 ∧
    RunService.Written (RxPost.asyncStep e (raiseSignal (sig j) x) t).journal c

def HoldJ (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (r j v : Nat)
    (y : PlatformState) : Prop :=
  ∃ h live, RunService.Running e sig b v h live y ∧
    (j < v → h ≤ r → ∃ c ∈ live ++ RunService.waiting y.nic.dev,
      c.producer = r ∧ Free e sig b c.id j v ∧ Arrived e sig b j c)

theorem obs_of (run : RunService.Running e sig b v h live y) (edge : Edge e sig v y z o)
    (bus : BusStep e (raiseSignal (sig v) y) t) :
    obsWith e sig b v = (complete e (raiseSignal (sig v) y) t).2 := by
  have atV : traceWith e sig b v = y := run.actual
  subst atV
  have ho := (PlatformStepResult.next.inj (edge.symm.trans (BusStep.retire bus))).2
  exact (next_trace edge).2.1.trans ho

theorem HoldJ.ofTick {hn : Nat} {L : List RxCompletion}
    (run : RunService.Running e sig b v h live y) (bus : BusStep e (raiseSignal (sig v) y) t)
    (obs : obsWith e sig b v = (complete e (raiseSignal (sig v) y) t).2)
    (tk : RunService.TickJ e sig b v hn L S y t)
    (wit : j < v → h ≤ r → ∃ c ∈ live ++ RunService.waiting y.nic.dev,
      c.producer = r ∧ Free e sig b c.id j v ∧ Arrived e sig b j c)
    (mono : h ≤ hn)
    (inS : ∀ c ∈ live ++ RunService.waiting y.nic.dev, c.producer = r → hn ≤ r → c ∈ S)
    (low : RunService.produced e sig b j ≤ r)
    (arrive : r < RunService.produced e sig b (j+1)) :
    HoldJ e sig b r j (v+1) (complete e (raiseSignal (sig v) y) t).1 := by
  obtain ⟨tail,run2,keep2,wnew⟩ := tk.2
  refine ⟨hn,L ++ tail,run2,?_⟩
  intro hj hr
  have atV : traceWith e sig b v = y := run.actual
  have atV1 := run2.actual
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with before | now
  · obtain ⟨c,mem,prod,free,arr⟩ := wit before (Nat.le_trans mono hr)
    have cS := inS c mem prod hr
    refine ⟨c,keep2.mem cS,prod,⟨?_,?_⟩,arr⟩
    · intro u lo hi
      rcases Nat.lt_or_eq_of_le hi with lt | eq
      · exact free.1 u lo (Nat.le_of_lt_succ lt)
      · rw [eq,atV1]
        unfold RxBufferPosted
        rw [run2.ring.no_reuse (keep2.mem cS)]
        exact Bool.false_ne_true
    · intro u lo hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | eq
      · exact free.2 u lo lt
      · have m := RunService.TickKeeps.midFree run.toScheduled bus tk.keeps cS
        rw [← atV] at m
        rw [eq]
        exact m
  · subst now
    have cnt := run2.ring.count
    have fr := run2.toScheduled.count
    obtain ⟨c,mem,prod⟩ := ordered_rank run2.ring.ranks hr (by omega)
    refine ⟨c,mem,prod,⟨?_,?_⟩,?_⟩
    · intro u lo hi
      have : u = j+1 := by omega
      rw [this,atV1]
      unfold RxBufferPosted
      rw [run2.ring.no_reuse mem]
      exact Bool.false_ne_true
    · intro u lo hi
      omega
    · exact ⟨y,t,atV,run.toScheduled.index,bus,obs,
        RunService.written_async run.toScheduled (wnew c mem (by omega))⟩

theorem HoldJ.step (hold : HoldJ e sig b r j v y) (tick : RingTick e sig b v y z o)
    (low : RunService.produced e sig b j ≤ r) (arrive : r < RunService.produced e sig b (j+1)) :
    HoldJ e sig b r j (v+1) z := by
  obtain ⟨h,live,run,wit⟩ := hold
  obtain ⟨edge,safe | rep⟩ := tick
  · obtain ⟨t,bus,rfl,rfl⟩ := retired_iff.mp edge
    have events := safe.events
    change RunService.Ordinary (barEvents (raiseSignal (sig v) y).nic.cfg t.external.ram) at events
    rw [(raised_fields _ _).1] at events
    have guard := run.capture edge bus safe
    exact HoldJ.ofTick run bus (obs_of run edge bus) (run.stepJ bus (safe.bus bus) events guard) wit
      (Nat.le_refl _) (fun _ mem _ _ => mem) low arrive
  · obtain ⟨t,w,h',c,live',bus,rfl,store,word,desc,run'⟩ := rep
    have obs := obs_of run edge bus
    obtain ⟨same,count⟩ := running_same run run'
    subst same
    cases live with
    | nil => simp at count
    | cons c0 rest =>
      have r0 : c0.producer = h := run.ring.rank
      have r1 : c.producer = h := run'.ring.rank
      have d0 := run.ring.entries c0 List.mem_cons_self
      have d1 := run'.ring.entries c List.mem_cons_self
      rw [r0] at d0
      rw [r1] at d1
      have s0 := (run.ring.packets c0 (List.mem_append_left _ List.mem_cons_self)).small
      have s1 := (run'.ring.packets c (List.mem_append_left _ List.mem_cons_self)).small
      have ids := descriptor_same d0 d1 s0 s1
      rw [← ids] at desc
      refine HoldJ.ofTick run bus obs (run.repostJ bus store word desc) wit (Nat.le_succ _) ?_ low
        arrive
      intro d mem prod hr
      rw [List.cons_append] at mem
      rcases List.mem_cons.mp mem with eq | tl
      · subst eq
        omega
      · exact tl

theorem HoldJ.span (path : Span e sig (RingTick e sig b) s0 x u0 y) (base : HoldJ e sig b r j s0 x)
    (low : RunService.produced e sig b j ≤ r) (arrive : r < RunService.produced e sig b (j+1)) :
    HoldJ e sig b r j u0 y := by
  revert base
  induction path with
  | zero => exact id
  | snoc _ _ tick ih => exact fun base => (ih base).step tick low arrive

def RingFromJ (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (k : Nat)
    (x : PlatformState) : Prop :=
  ∃ s0 x0 h0 live0, RunService.Running e sig b s0 h0 live0 x0 ∧
    RunService.produced e sig b (s0 - 1) = 0 ∧
    (∀ c ∈ live0 ++ RunService.waiting x0.nic.dev, Arrived e sig b (s0 - 1) c) ∧
    Span e sig (RingTick e sig b) s0 x0 k x

end Kernel.Proofs.Direct.RunIngress.RxCopy
