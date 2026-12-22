import Harness.Proofs.ScheduledClose

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Harness.Spec.Runtime Kernel.Spec.Guarantees.Definitions
open _root_.JobChannel.Harness Controller Controller.Dispatch Controller.Writing
open X86.Machine X86Proofs JobChannel.Startup JobChannel.Startup.Virtual
open JobChannel.CoreTransfer JobChannel.Gate
open Core (CPU)
open Pipes (Tape)
open Low.Sched (M R)
open Low.Transfer (userAt homeOf)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n i j t : Nat} {log : Tape} {d : Pipe}
  {s a z origin : CPU} {v : Low.Word} {data : Bytes} {signals rest : List Signal} {back : Bool}

structure CallViews (r : KernelRun) (k i t : Nat) (d : Pipe) (s z : CPU)
    (source : BitVec 5 → Low.Word) : Prop where
  regsS : ∀ u : BitVec 5, u.toNat < 16 → gpr s u = source u
  regsT : ∀ u : BitVec 5, u.toNat < 16 → gpr z u = R r (k+t) u
  ramS : s.external = Startup.Window.virtual Core.home Slot2.pages (M r (k+i))
  ramT : z.external = Startup.Window.virtual Core.home Slot2.pages (M r (k+t))
  hereT : Here z (sysOff d + 2)
  hiRegs : ∀ u : BitVec 5, 16 ≤ u.toNat → gpr z u = gpr s u

private theorem CallViews.noCopy {source : BitVec 5 → Low.Word}
    (h : CallViews r k i t d s z source) (ax : R r (k+t) 0 = v)
    (kept : ∀ u : BitVec 5, u.toNat < 16 → u ≠ 0 → u ≠ 1 → u ≠ 11 →
      R r (k+t) u = source u)
    (high : Low.High (M r (k+t)) (M r (k+i))) :
    Resumes d s z v ∧ (∀ lo hi : Nat, JobChannel.Broker.Linked.Binary.Change s z lo hi) := by
  constructor
  · refine ⟨h.hereT, (h.regsT 0 (by decide)).trans ax, ?_⟩
    intro u hu
    by_cases lt : u.toNat < 16
    · rw [h.regsT u lt, h.regsS u lt]
      apply kept u lt <;> intro e <;> apply hu <;> simp [e]
    · exact h.hiRegs u (by omega)
  have same (x : Low.Word) : PhysicalMemory.read z.external x = PhysicalMemory.read s.external x := by
    rw [h.ramT, h.ramS]
    cases tr : (Startup.Window.view Core.home Slot2.pages).vaToPa x with
    | none => simp [PhysicalMemory.read, tr]
    | some pa =>
      rw [Harness.Proofs.KernelSupport.LifterPaging.mapped_read _ tr, Harness.Proofs.KernelSupport.LifterPaging.mapped_read _ tr]
      obtain ⟨mapped,addr⟩ := Startup.Window.translates.mp tr
      have paNat : pa.toNat = Core.home.data * 4096 + (x.toNat - Startup.Window.startVA) := by
        rw [←addr]; exact Low.Transfer.userNat Core.home mapped
      have base : Core.home.data * 4096 = (c6iMetalLayout.slotBase 2).toNat :=
        (Low.Transfer.layouts 2).2.2.2.1
      have bound : 2^32 ≤ (c6iMetalLayout.slotBase 2).toNat :=
        (by decide +kernel : ∀ slot : Fin 16, 2^32 ≤ (c6iMetalLayout.slotBase slot).toNat) 2
      exact high pa (.inr (by omega))
  intro lo hi
  refine ⟨?_, fun x _ => same x⟩
  intro ty p len acc
  refine ⟨acc.1, fun u hu => ?_⟩
  change (PhysicalMemory.read z.external (p + BitVec.ofNat 64 u)).isSome = true
  rw [same]; exact acc.2 u hu

theorem eofCoreReturn (dir : d.writes = false) (done : EofResult r k i t d)
    (tape : WaitTape log i t)
    (view : CallViews r k i t d s z (fun u => parkedWord r (k+i) d (savedIndex u))) :
    Core.Return d s z 0 [] ∧ Core.Contact log i t d [] := by
  obtain ⟨resume,frame⟩ := view.noCopy done.rax done.regs done.high
  have len : ([] : Bytes).length = copied s 0 := by
    unfold copied
    rw [ite_eq_right (fun h => (show ¬ 0 < (0#64).toInt by decide) h.1)]
    rfl
  exact ⟨.take dir ⟨resume,len,fun u hu => by simp at hu,frame _ _⟩
    ⟨fun ne => absurd rfl ne⟩, .none (waitUnobserved done.idle.order tape)⟩

theorem epipeCoreReturn (dir : d.writes = true) (done : EpipeResult r k i t d)
    (tape : WaitTape log i t) (view : CallViews r k i t d s z (R r (k+i))) :
    Core.Return d s z 0xffffffffffffffe0#64 [] ∧ Core.Contact log i t d [] := by
  obtain ⟨resume,frame⟩ := view.noCopy done.rax done.regsKept done.high
  have len : ([] : Bytes).length = copied s 0xffffffffffffffe0#64 := by
    unfold copied
    rw [ite_eq_right (fun h => (show ¬ 0 < (0xffffffffffffffe0#64).toInt by decide) h.1)]
    rfl
  exact ⟨.send dir ⟨resume,frame 0 0⟩ ⟨len,fun ne => absurd rfl ne⟩,
    .none (waitUnobserved done.idle.order tape)⟩

inductive CompiledCall (r : KernelRun) (k : Nat) (log : Tape) (d : Pipe) :
    Nat → CPU → Nat → CPU → Low.Word → Bytes → Prop where
  | exchange {i t1 n1 pub cut t : Nat} {s z : CPU} {buf : Low.Word} {data : Bytes}
      (dir : d.writes = false)
      (done : Low.Exchange.ExchangeResult r k i t1 n1 pub cut t d buf data)
      (tape : ExchangeTape log i pub cut t d data)
      (view : CallViews r k i t d s z (R r (k+i)))
      (span : Startup.Window.Span Slot2.pages buf.toNat data.length)
      (fd : R r (k+i) 7 = Low.num (Pipes.fd d false).val)
      (ptr : R r (k+i) 6 = buf)
      (fit : data.length ≤ (R r (k+i) 2).toNat)
      (cap : (R r (k+i) 2).toNat ≤ chunkMax) :
      CompiledCall r k log d i s t z (Low.num data.length) data
  | write {i pub t : Nat} {s z : CPU} {buf : Low.Word} {data : Bytes}
      (dir : d.writes = true)
      (done : WriteResult r k i pub t d data)
      (tape : SingleTape log i pub t (.send d data))
      (view : CallViews r k i t d s z (R r (k+i)))
      (span : Startup.Window.Span Slot2.pages buf.toNat data.length)
      (src : Pipes.HoldsBytes (M r (k+i)) (userAt (homeOf (Pipes.actor d true)) buf) data)
      (fd : R r (k+i) 7 = Low.num (Pipes.fd d true).val)
      (ptr : R r (k+i) 6 = buf)
      (cnt : (R r (k+i) 2).toNat = data.length) :
      CompiledCall r k log d i s t z (Low.num data.length) data
  | eof {i t : Nat} {s z : CPU} (dir : d.writes = false) (done : EofResult r k i t d)
      (tape : WaitTape log i t)
      (view : CallViews r k i t d s z (fun u => parkedWord r (k+i) d (savedIndex u))) :
      CompiledCall r k log d i s t z 0 []
  | epipe {i t : Nat} {s z : CPU} (dir : d.writes = true) (done : EpipeResult r k i t d)
      (tape : WaitTape log i t) (view : CallViews r k i t d s z (R r (k+i))) :
      CompiledCall r k log d i s t z 0xffffffffffffffe0#64 []

theorem CompiledCall.toReturn (h : CompiledCall r k log d i s t z v data) :
    Core.Return d s z v data ∧ Core.Contact log i t d data := by
  cases h with
  | exchange dir done tape view span fd ptr fit cap =>
    exact exchangeCoreReturn dir done tape span view.regsS view.regsT view.ramS view.ramT
      fd ptr fit cap view.hereT view.hiRegs
  | write dir done tape view span src fd ptr cnt =>
    exact writeCoreReturn dir done tape span src view.regsS view.regsT view.ramS view.ramT
      fd ptr cnt view.hereT view.hiRegs
  | eof dir done tape view => exact eofCoreReturn dir done tape view
  | epipe dir done tape view => exact epipeCoreReturn dir done tape view

theorem CompiledCall.extend (h : CompiledCall r k log d i s t z v data)
    (prior : CompiledSeries r k log i) : CompiledSeries r k log t := by
  cases h with
  | exchange _ done tape => exact prior.exchange (fun _ => done) tape
  | write _ done tape => exact prior.single (fun _ => done.single) tape
  | eof _ done tape => exact prior.ofEof done tape
  | epipe _ done tape => exact prior.ofEpipe done tape

inductive CompiledGap (r : KernelRun) (k : Nat) (log : Tape) : Nat → Nat → Prop where
  | refl {i : Nat} : CompiledGap r k log i i
  | wait {i j : Nat} (idle : Pipes.Waits r k i j) (tape : WaitTape log i j) :
      CompiledGap r k log i j
  | other {i : Nat} (step : Pipes.Unrelated r (k+i)) (row : log i = ⟨.idle,false⟩) :
      CompiledGap r k log i (i+1)
  | peer {i j cut : Nat} {d : Pipe} {b : Bytes}
      (done : Pipes.Single r k i cut j (if d.writes then .take d b else .send d b))
      (tape : SingleTape log i cut j (if d.writes then .take d b else .send d b)) :
      CompiledGap r k log i j
  | trans {i j t : Nat} (first : CompiledGap r k log i j) (last : CompiledGap r k log j t) :
      CompiledGap r k log i t

theorem CompiledGap.unobserved (h : CompiledGap r k log i j) : Core.Unobserved log i j := by
  induction h with
  | refl => exact ⟨Nat.le_refl _, by intros; omega⟩
  | wait idle tape => exact waitUnobserved idle.order tape
  | @other i _ row =>
    refine ⟨by omega, ?_⟩
    intro t lo hi d
    rw [show t = i by omega, row]; cases d <;> rfl
  | peer done tape => exact peerSingleUnobserved done tape
  | @trans _ mid _ _ _ first last =>
    refine ⟨Nat.le_trans first.1 last.1, ?_⟩
    intro t lo hi
    by_cases lt : t < mid
    · exact first.2 t lo lt
    · exact last.2 t (by omega) hi

theorem CompiledGap.extend (h : CompiledGap r k log i j)
    (prior : CompiledSeries r k log i) : CompiledSeries r k log j := by
  induction h with
  | refl => exact prior
  | wait idle tape => exact prior.wait (fun _ => idle) tape
  | other step row => exact prior.other step row
  | peer done tape => exact prior.single (fun _ => done) tape
  | trans _ _ first last => exact last (first prior)

inductive CompiledVisit (r : KernelRun) (k : Nat) (log : Tape) (origin : CPU) (d : Pipe) :
    Nat → CPU → List Signal → Nat → CPU → List Signal → Bool → Bytes → Prop where
  | cpu {s a z : CPU} {rs left : List Signal} {i j : Nat} {back : Bool} {data : Bytes}
      (user : ¬ TrapPc s.RIP) (before : s.RIP ≠ stackTop origin)
      (step : stepTo s a) (more : CompiledVisit r k log origin d i a rs j z left back data) :
      CompiledVisit r k log origin d i s rs j z left back data
  | ret {s : CPU} {rs : List Signal} {i j : Nat} (pc : s.RIP = stackTop origin)
      (blank : CompiledGap r k log i j) : CompiledVisit r k log origin d i s rs j s rs true []
  | wait {s : CPU} {i j : Nat} (pc : TrapPc s.RIP) (blank : CompiledGap r k log i j) :
      CompiledVisit r k log origin d i s [] j s [] false []
  | park {s z : CPU} {rs left : List Signal} {i j t : Nat} {back : Bool} {data : Bytes}
      (atCall : TrapPc s.RIP) (quiet : CompiledGap r k log i t)
      (more : CompiledVisit r k log origin d t s rs j z left back data) :
      CompiledVisit r k log origin d i s (.park :: rs) j z left back data
  | reply {s a z : CPU} {v : BitVec 64} {rs left : List Signal}
      {i j t : Nat} {back : Bool} {b data : Bytes} (atCall : TrapPc s.RIP)
      (call : CompiledCall r k log d i s t a v b)
      (more : CompiledVisit r k log origin d t a rs j z left back data) :
      CompiledVisit r k log origin d i s (.reply v :: rs) j z left back (b ++ data)

theorem CompiledVisit.toVisit
    (h : CompiledVisit r k log origin d i s signals j z rest back data) :
    Core.Visit log origin d i s signals j z rest back data := by
  induction h with
  | cpu user before step _ ih => exact .cpu user before step ih
  | ret pc gap => exact .ret pc gap.unobserved
  | wait pc gap => exact .wait pc gap.unobserved
  | park pc gap _ ih => exact .park pc gap.unobserved ih
  | reply pc call _ ih =>
    obtain ⟨kernel,commit⟩ := call.toReturn
    exact .reply pc kernel commit ih

theorem CompiledVisit.extend
    (h : CompiledVisit r k log origin d i s signals j z rest back data)
    (prior : CompiledSeries r k log i) : CompiledSeries r k log j := by
  induction h with
  | cpu _ _ _ _ ih => exact ih prior
  | ret _ gap | wait _ gap => exact gap.extend prior
  | park _ gap _ ih => exact ih (gap.extend prior)
  | reply _ call _ ih => exact ih (call.extend prior)

inductive CompiledWalk (r : KernelRun) (k : Nat) (log : Tape) (n : Nat) : Nat → CPU → List Signal → Prop where
  | done {i : Nat} {s : CPU} {rs : List Signal} (idle : CompiledGap r k log i n) :
      CompiledWalk r k log n i s rs
  | step {i j : Nat} {s a z : CPU} {rs left : List Signal} {d : Pipe} {back : Bool}
      {data : Bytes} (go : Travel s a) (pc : a.RIP = pcAt 0xb00)
      (fd : dword a 7 = BitVec.ofNat 32 d.fd)
      (visit : CompiledVisit r k log a d i a rs j z left back data)
      (next : back = true → CompiledWalk r k log n j z left)
      (last : back = false → CompiledGap r k log j n) : CompiledWalk r k log n i s rs

theorem CompiledWalk.toWalk (h : CompiledWalk r k log n i s signals) :
    Core.Walk log n i s signals := by
  induction h with
  | done gap => exact .done gap.unobserved
  | step go pc fd visit _ last ih =>
    exact .step go pc fd visit.toVisit ih (fun stop => (last stop).unobserved)

theorem CompiledWalk.extend (h : CompiledWalk r k log n i s signals)
    (prior : CompiledSeries r k log i) : CompiledSeries r k log n := by
  induction h with
  | done gap => exact gap.extend prior
  | @step _ _ _ _ _ _ _ _ back _ _ _ _ visit _ last ih =>
    have mid := visit.extend prior
    cases eq : back with
    | true => exact ih eq mid
    | false => exact (last eq).extend mid

theorem CompiledWalk.series (h : CompiledWalk r k log n 0 s signals) :
    CompiledSeries r k log n :=
  h.extend .start

variable {ed : Edition} {prelude : Nat}

theorem CompiledWalk.toReplay (h : CompiledWalk r k log n 0 s signals)
    (entry : Gate.Steps (Core.start r k ed) s prelude) : Core.Replay r k n ed prelude log :=
  ⟨s,signals,entry,h.toWalk⟩

open Disclosure hiding sent
variable {x : Session} {ρ σ : Type} {tls : Engine ρ AppInput} {drv : Device.Driver σ}
  {coin : ρ}

end JobChannel.HTTPS.Agent
