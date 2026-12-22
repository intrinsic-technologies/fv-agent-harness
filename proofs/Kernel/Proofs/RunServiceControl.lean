import Kernel.Proofs.RunServiceQueue
import Kernel.Proofs.RunServiceFields
import Kernel.Proofs.ServiceTailStage
import Kernel.Spec.Guarantees.Dma

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Guarantees
open scoped Service
open Service.Shadow (Upon)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s t : Kernel.Proofs.Checked.Ena.Step cfg m} {d : Ena.Device}

def NonRx : DmaCause → Prop
  | .other | .aenq .. | .txCq .. => True
  | _ => False

theorem NonRx.valid {w : DmaWrite} (h : NonRx w.cause) (x y : Ena.Device) :
    Dma.receiveWrite x y w := by
  unfold Dma.receiveWrite
  cases eq : w.cause <;> rw [eq] at h <;> first | trivial | exact False.elim h

structure Stores (P : Ena.Device → Prop) (R : DmaWrite → Prop) (s : Kernel.Proofs.Checked.Ena.Step cfg m) : Prop where
  dev : P s.nic
  log : ∀ w ∈ s.journalRev, R w

namespace Stores

variable {P : Ena.Device → Prop} {R : DmaWrite → Prop}

theorem byte (h : Stores P R s) (a : Nat) (v : UInt8) (c : DmaCause)
    (allow : R ⟨c,BitVec.ofNat 64 a,v⟩) : Stores P R (putByte s a v c) := by
  dsimp only [putByte]
  split
  · refine ⟨h.dev,?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | old
    · exact allow
    · exact h.log _ old
  · exact h

theorem scalar (h : Stores P R s) (a n v : Nat) (c : DmaCause)
    (allow : ∀ j < n, ∀ b, R ⟨c,BitVec.ofNat 64 (a+j),b⟩) :
    Stores P R (putField s a n v c) := by
  unfold putField
  apply List.foldlRecOn (motive := Stores P R) _ _ h
  intro t ht i hi
  exact ht.byte _ _ _ (allow i (List.mem_range.mp hi) _)

theorem bytes (h : Stores P R s) (a : Nat) (f : ByteArray) (c : DmaCause)
    (allow : ∀ j < f.size, ∀ b, R ⟨c,BitVec.ofNat 64 (a+j),b⟩) :
    Stores P R (putBytes s a f c) := by
  unfold putBytes
  apply List.foldlRecOn (motive := Stores P R) _ _ h
  intro t ht i hi
  exact ht.byte _ _ _ (allow i (List.mem_range.mp hi) _)

end Stores

structure Unposted (d x : Ena.Device) : Prop where
  sources : (x.ctrl.rxPool = d.ctrl.rxPool ∧ waiting x = waiting d) ∨
    (x.ctrl.rxPool = [] ∧ waiting x = [])
  queue : ∀ q, x.rx = some q → 0 < q.posted →
    ∃ start, d.rx = some start ∧ start.head = q.head ∧ start.posted = q.posted ∧
      start.cqBase = q.cqBase ∧ start.depth = q.depth

def Before (d : Ena.Device) (s : Kernel.Proofs.Checked.Ena.Step cfg m) : Prop :=
  Stores (Unposted d) (fun w => NonRx w.cause) s

namespace Before

theorem init (cfg : Ena.Config) (d : Ena.Device) (m : Ram) : Before d (beginStep cfg d m) :=
  ⟨⟨.inl ⟨rfl,rfl⟩,fun q h _ => ⟨q,h,rfl,rfl,rfl,rfl⟩⟩,by intro w hw; contradiction⟩

theorem empty (h : Before d s) (pool : d.ctrl.rxPool = []) (pending : d.ctrl.pendingRx = none)
    (backlog : d.ctrl.rxBacklog = []) :
    s.nic.ctrl.rxPool = [] ∧ s.nic.ctrl.pendingRx = none ∧ s.nic.ctrl.rxBacklog = [] := by
  have done : s.nic.ctrl.rxPool = [] ∧ waiting s.nic = [] := by
    rcases (Stores.dev h).sources with ⟨same,ws⟩ | cleared
    · exact ⟨same.trans pool,ws.trans (by simp [waiting,pending,backlog])⟩
    · exact cleared
  refine ⟨done.1,?_⟩
  have ws := done.2
  cases hp : s.nic.ctrl.pendingRx <;> simp [waiting,hp] at ws ⊢
  exact ws

theorem scalar (h : Before d s) (a n v : Nat) {c : DmaCause} (hc : NonRx c) :
    Before d (putField s a n v c) :=
  Stores.scalar h _ _ _ _ (fun _ _ _ => hc)

theorem bytes (h : Before d s) (a : Nat) (f : ByteArray) {c : DmaCause} (hc : NonRx c) :
    Before d (putBytes s a f c) :=
  Stores.bytes h _ _ _ (fun _ _ _ => hc)

theorem ctrl (h : Before d s) (u : ControllerState)
    (pool : u.rxPool = s.nic.ctrl.rxPool) (p : u.pendingRx = s.nic.ctrl.pendingRx)
    (b : u.rxBacklog = s.nic.ctrl.rxBacklog) : Before d (withCtrl s u) := by
  have prev := Stores.dev h
  refine ⟨⟨?_,prev.queue⟩,Stores.log (s := s) h⟩
  simp only [waiting,withCtrl,pool,p,b]
  exact prev.sources

theorem txQueue (h : Before d s) (q : IoQueue) : Before d (withQueue s true q) :=
  ⟨⟨(Stores.dev h).sources,(Stores.dev h).queue⟩,Stores.log (s := s) h⟩

theorem dropTx (h : Before d s) : Before d {s with nic := {s.nic with tx := none}} :=
  ⟨⟨(Stores.dev h).sources,(Stores.dev h).queue⟩,Stores.log (s := s) h⟩

theorem head (h : Before d s) (v : Nat) :
    Before d {s with nic := {s.nic with adminHead := v}} :=
  ⟨⟨(Stores.dev h).sources,(Stores.dev h).queue⟩,Stores.log (s := s) h⟩

theorem branch {p : Prop} [Decidable p] (h : Before d s) (r : Before d t) :
    Before d (if p then s else t) := by split <;> assumption

theorem choose {p : Prop} [Decidable p] {a b : Kernel.Proofs.Checked.Ena.Step cfg m × Nat}
    (h : Before d a.1) (r : Before d b.1) : Before d (if p then a else b).1 := by
  split <;> assumption

private theorem freshQueue (h : Before d s) (tx : Bool) (q : IoQueue) (zero : q.posted = 0) :
    Before d (withQueue s tx q) := by
  cases tx
  · refine ⟨⟨(Stores.dev h).sources,?_⟩,Stores.log (s := s) h⟩
    intro q' eq pos
    obtain rfl := Option.some.inj (show some q = some q' from eq)
    omega
  · exact h.txQueue q

private theorem erase (h : Before d s) :
    Before d (withCtrl s {s.nic.ctrl with rxPool := [], pendingRx := none, rxBacklog := []}) :=
  ⟨⟨.inr ⟨rfl,rfl⟩,(Stores.dev h).queue⟩,Stores.log (s := s) h⟩

private theorem dropRx (h : Before d s) : Before d {s with nic := {s.nic with rx := none}} := by
  refine ⟨⟨(Stores.dev h).sources,?_⟩,Stores.log (s := s) h⟩
  intro q eq
  change none = some q at eq
  contradiction

private theorem detach (h : Before d s) {tx : Bool} {q : IoQueue}
    (hit : queue s.nic tx = some q) (sq : Option Nat) (live : Bool) :
    Before d (withQueue s tx {q with sqBase := sq, cqLive := live}) := by
  cases tx
  · refine ⟨⟨(Stores.dev h).sources,?_⟩,Stores.log (s := s) h⟩
    intro q' eq pos
    obtain rfl := Option.some.inj
      (show some {q with sqBase := sq, cqLive := live} = some q' from eq)
    exact (Stores.dev h).queue q hit pos
  · exact h.txQueue _

private def Tagged (d : Ena.Device) (r : Kernel.Proofs.Checked.Ena.Step cfg m × Nat) := Before d r.1

private theorem tag (h : Before d s) (n : Nat) : Tagged d (s,n) := h

theorem cq (h : Before d s) (cmd : ByteArray) (out : Nat) :
    Before d (createCq s cmd out).1 := by
  change Tagged d _
  simp only [createCq,Id.run,pure,bind]
  repeat' first
    | with_reducible apply tag
    | with_reducible exact h
    | with_reducible apply scalar
    | with_reducible apply freshQueue
    | with_reducible exact h.ctrl _ rfl rfl rfl
    | rfl
    | exact trivial
    | split

theorem sq (h : Before d s) (cmd : ByteArray) (out : Nat) :
    Before d (createSq s cmd out).1 := by
  change Tagged d _
  simp only [createSq,Id.run,pure]
  repeat' first
    | with_reducible apply tag
    | with_reducible exact h
    | with_reducible apply scalar
    | with_reducible apply freshQueue
    | with_reducible exact h.ctrl _ rfl rfl rfl
    | rfl
    | exact trivial
    | split

private theorem destroy_sq (h : Before d s) (cmd : ByteArray) : Tagged d (destroySq s cmd) := by
  simp only [destroySq,Id.run,pure]
  split
  · exact h
  split
  · rename_i q hq
    split
    · exact h
    apply tag
    let t := if field cmd 6 1 / 32 == 1 then
        withCtrl s {s.nic.ctrl with txSqDestroyed := true, txTail := none}
      else withCtrl s {s.nic.ctrl with rxPool := [], pendingRx := none, rxBacklog := []}
    have ht : Before d t := branch (h.ctrl _ rfl rfl rfl) h.erase
    have same : t.nic.tx = s.nic.tx ∧ t.nic.rx = s.nic.rx := by
      unfold t
      split <;> exact ⟨rfl,rfl⟩
    refine ht.detach (q := q) (tx := field cmd 6 1 / 32 == 1) ?_ none q.cqLive
    rw [queue,same.1,same.2]
    exact hq
  · exact h

private theorem destroy_cq (h : Before d s) (cmd : ByteArray) : Tagged d (destroyCq s cmd) := by
  simp only [destroyCq,Id.run,pure]
  repeat' first
    | with_reducible apply tag
    | with_reducible exact h
    | with_reducible apply txQueue
    | with_reducible apply dropTx
    | with_reducible apply dropRx
    | with_reducible exact h.erase
    | with_reducible exact h.ctrl _ rfl rfl rfl
    | with_reducible apply detach
    | exact h.ctrl _ rfl rfl rfl
    | assumption
    | split

private theorem words (h : Before d s) (a : Nat) (ws : List Nat) :
    Before d (putWords s a ws) := by
  apply List.foldlRecOn (motive := Before d) _ _ h
  rintro t ht ⟨w,j⟩ _
  exact ht.scalar _ _ _ (c := .other) trivial

theorem command (h : Before d s) (cmd : ByteArray) (out : Nat) :
    Before d (adminCommand s cmd out).1 := by
  simp only [adminCommand]
  split
  · exact h.sq _ _
  · exact h.destroy_sq _
  · exact h.cq _ _
  · exact h.destroy_cq _
  all_goals
    repeat' first
      | with_reducible apply choose
      | with_reducible exact h
      | with_reducible apply ctrl
      | with_reducible apply scalar
      | with_reducible apply bytes
      | with_reducible apply words
      | rfl
      | exact trivial
      | split

theorem one (h : Before d s) (i : Ena.Input) (aq acq depth cdepth : Nat) :
    Upon (Before d) (adminOne i aq acq depth cdepth s) := by
  simp only [adminOne]
  apply Upon.checked
  intro _
  apply Upon.input
  intro cmd _
  let out := ringEntry acq cdepth 64 s.nic.adminHead
  have first := h.scalar (out + 4) 60 0 (c := .other) trivial
  have result := choose (p := (i.adminError != 0 || decide (s.nic.adminHead ≥ 11) &&
      (i.badCommandId || i.badAdminFlags || i.badAdminPhase || i.adminExtended.toNat != 0)) = true)
    (a := (putField s (out+4) 60 0,i.adminError.toNat)) first (first.command cmd out)
  apply Upon.some
  apply head
  repeat' first
    | with_reducible exact result
    | with_reducible apply branch
    | with_reducible apply scalar
    | with_reducible apply ctrl
    | rfl
    | exact trivial

theorem admin (h : Before d s) (i : Ena.Input) (tail : Nat) :
    Before d (adminNotify i s tail) := by
  simp only [adminNotify,Id.run,pure]
  repeat' first
    | with_reducible exact h
    | with_reducible exact Upon.loop (P := Before d) (fun _ ht => ht.one i _ _ _ _) h _
    | split

theorem readless_response (h : Before d s) (v : Nat) : Before d (readless s v) := by
  simp only [readless]
  split
  · iterate 3 apply scalar
    all_goals first | exact h | exact trivial
  · exact h

theorem control (h : Before d s) (i : Ena.Input) : Before d (serviceControl s i) := by
  unfold serviceControl
  dsimp -zeta only [Id.run]
  extract_lets
  rename_i initial done send offer run old
  have send_ok {a : Kernel.Proofs.Checked.Ena.Step cfg m} (ha : Before d a) : Before d (send () a) := by
    simp only [send,done,pure]
    split
    · apply branch
      · apply ctrl
        · apply scalar
          · iterate 2 apply bytes
            all_goals first | exact ha | exact trivial
          · trivial
        all_goals simp only [field_nic,bytes_nic]
      · exact ha
    · exact ha
  have offer_ok {a : Kernel.Proofs.Checked.Ena.Step cfg m} (ha : Before d a) : Before d (offer () a) := by
    simp only [offer]
    split
    · rename_i event _
      apply branch
      · apply branch
        · exact send_ok (ha.ctrl {a.nic.ctrl with pendingEvents := a.nic.ctrl.pendingEvents ++ [event.data]} rfl rfl rfl)
        · exact send_ok ha
      · exact send_ok ha
    · exact send_ok ha
  have run_ok {a : Kernel.Proofs.Checked.Ena.Step cfg m} (ha : Before d a) : Before d (run () a) := by
    simp only [run]
    split
    · exact branch (offer_ok ((ha.ctrl {a.nic.ctrl with adminTail := none} rfl rfl rfl).admin _ _)) (offer_ok ha)
    · exact offer_ok ha
  simp only [old,initial]
  split
  · exact branch (run_ok ((h.ctrl {s.nic.ctrl with readRequest := none} rfl rfl rfl).readless_response _)) (run_ok h)
  · exact run_ok h

end Before

end Kernel.Proofs.Direct.RunService
