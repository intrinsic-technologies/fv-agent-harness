import Harness.Proofs.IrqPipeClock
import Harness.Proofs.IrqReleaseWalk

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Pipes
open _root_.JobChannel.Harness Kernel.Spec Kernel.Spec.Platform X86.Machine
open Low (Word NoIssue)
open Low.Irq (Clock expand)

structure SameRing (a b : Slot) : Prop where
  live : a.allocated = b.allocated
  count : a.buffer.used = b.buffer.used
  cells : ∀ i < chunkMax, a.buffer.atIndex i = b.buffer.atIndex i

namespace SameRing

variable {a b u v : Slot} {j : Journal}

theorem of_ram {m n : Ram} (h : ∀ x : Word, x.toNat < 0x220000 → m[x]? = n[x]?)
    (d : Pipe) : SameRing (sample m d) (sample n d) := by
  have byte (p : Word) (hp : p.toNat < 0x220000) : ramReadByte m p = ramReadByte n p :=
    congrArg (fun o : Option UInt8 => o.getD 0) (h p hp)
  have word (p : Word) (hp : p.toNat + 4 ≤ 0x220000) : ramReadU32 m p = ramReadU32 n p := by
    apply word_congr
    intro i hi
    apply byte
    rw [small_add (by omega)]
    omega
  have bd := baseLow d
  have addr := countVal d
  constructor
  · exact congrArg (fun w : UInt32 => w == 1) (word (base d) (by omega))
  · exact congrArg UInt32.toNat (word (base d + 16) (by omega))
  · intro i hi
    have := cellVal d hi
    unfold chunkMax at hi
    exact byte (cell d i) (by omega)

theorem payload (h : SameRing a u) (j : Journal) (n : Nat) :
    (j.view a).peek n = (j.view u).peek n :=
  Same.peek (Same.all (r := j.view u) (t := j.view a) h.cells n) rfl

theorem sent (h : SameRing a u) (g : SameRing b v) (j : Journal) :
    pushed j a b = pushed j u v := by
  rw [pushed,pushed,h.count,g.count]
  apply List.ext_getElem
  · rw [bytes_length,bytes_length]
  intro i _ _
  simp only [bytes,List.getElem_ofFn]
  exact g.cells _ ((j.view b).in_range _)

theorem taken (h : SameRing a u) (g : SameRing b v) (j : Journal) :
    popped j a b = popped j u v := by
  rw [popped,popped,h.count,g.count,h.payload]

theorem step (h : SameRing a u) (g : SameRing b v) (j : Journal) :
    update j a b = update j u v := by
  have retireEq : retire j a = retire j u := by
    unfold retire
    change {j with lost := some ((j.view a).peek a.buffer.used)} =
      {j with lost := some ((j.view u).peek u.buffer.used)}
    rw [h.count,h.payload]
  rw [update,update,g.live,retireEq,commit,commit,h.sent g,h.taken g]

theorem kept (h : SameRing a u) (g : SameRing b v) (f : Preserves j u v) :
    Preserves j a b := by
  refine ⟨fun live on => Nat.le_trans (Nat.le_of_eq g.count) (f.capacity live (g.live.symm.trans on)),?_⟩
  intro live on i hi
  have ix := (j.view a).in_range i
  exact (g.cells _ ix).trans ((f.cells live (g.live.symm.trans on) i
    (Nat.lt_of_lt_of_eq hi h.count)).trans (h.cells _ ix).symm)

theorem changes (h : SameRing a u) (g : SameRing b v) (j : Journal) :
    increase j a b = increase j u v ∧ decrease j a b = decrease j u v := by
  unfold increase decrease
  rw [g.live,h.sent g,h.taken g]
  exact ⟨rfl,rfl⟩

end SameRing

variable {r : KernelRun} {k n : Nat} {cut hit : Nat → Nat} {log : Tape}

theorem Checked.singleDelta {i t : Nat} {evt : Transfer} (h : Checked r k log n)
    (rows : SingleTape log i t n evt) (lo : i ≤ t) (hi : t < n) (d : Pipe) :
    sent r k n d = sent r k i d ++ evt.out d ∧
    taken r k n d = taken r k i d ++ evt.incoming d := by
  have gap (a b : Nat) (first : i ≤ a) (last : b ≤ n) (le : a ≤ b)
      (apart : ∀ j, a ≤ j → j < b → j ≠ t) :
      sent r k b d = sent r k a d ∧ taken r k b d = taken r k a d := by
    induction le with
    | refl => exact ⟨rfl,rfl⟩
    | @step j prev ih =>
      obtain ⟨s,r⟩ := ih (by omega) (fun z left right => apart z left (by omega))
      have effect := h.effect j last d
      rw [rows.1 j (Nat.le_trans first prev) last (apart j prev (Nat.lt_succ_self j))] at effect
      rw [sent_next,taken_next,effect.1,effect.2,s,r]
      exact ⟨List.append_nil _,List.append_nil _⟩
  obtain ⟨s,r⟩ := gap i t (Nat.le_refl _) (by omega) lo (by intros; omega)
  obtain ⟨u,v⟩ := gap (t+1) n (by omega) (Nat.le_refl _) hi (by intros; omega)
  have event := h.effect t hi d
  rw [rows.2] at event
  rw [u,v,sent_next,taken_next,s,r,event.1,event.2]
  exact ⟨rfl,rfl⟩

structure Clocked (r : KernelRun) (k : Nat) (cut hit : Nat → Nat)
    (image : Nat → Pipe → Slot) (history : Nat → Pipe → Journal) (log : Tape) (n : Nat)
    : Prop where
  clock : Clock cut hit
  start : Open (r.state k).cpu.external
  first : ∀ d, history 0 d = empty
  next : ∀ i < n, ∀ d, history (i+1) d = update (history i d) (image i d) (image (i+1) d)
  pre : ∀ i < n, ∀ d, SameRing (slot r k (hit i) d) (image i d)
  post : ∀ i < n, ∀ d, SameRing (slot r k (hit i+1) d) (image (i+1) d)
  padding : ∀ i < n, ∀ j, cut i ≤ j → j < hit i → Stays r (k+j) ∧ NoIssue r (k+j)
  frame : ∀ i < n, ∀ d, Preserves (history i d) (image i d) (image (i+1) d)
  action : ∀ i < n, ∀ d,
    increase (history i d) (image i d) (image (i+1) d) = (log i).event.out d ∧
    decrease (history i d) (image i d) (image (i+1) d) = (log i).event.incoming d
  passive : ∀ i < n, (log i).passive = true → NoIssue r (k+hit i)

namespace Clocked

variable {image : Nat → Pipe → Slot} {history : Nat → Pipe → Journal}

theorem checked (h : Clocked r k cut hit image history log n) (i : Nat) (hi : i ≤ n) :
    Checked r k (expand hit log) (cut i) ∧ ∀ d, record r k (cut i) d = history i d := by
  induction i with
  | zero =>
    rw [h.clock.zero]
    exact ⟨⟨⟨h.start,fun _ lt => by omega⟩,fun _ lt => by omega,fun _ lt => by omega⟩,
      fun d => (h.first d).symm⟩
  | succ i ih =>
    obtain ⟨prev,atCut⟩ := ih (by omega)
    have wait (t : Nat) (lo : cut i ≤ t) (lt : t ≤ hit i) : Waits r k (cut i) t := by
      induction lo with
      | refl => exact .refl prev.frames
      | @step t lo ih =>
        have w := ih (by omega)
        obtain ⟨stay,silent⟩ := h.padding i hi t lo lt
        exact w.add (Idle.of_all w.frames stay.all) silent
    have span := wait (hit i) (h.clock.order i) (Nat.le_refl _)
    have prior := prev.appendWait span (fun _ lo hi => h.clock.pause log lo hi)
    have matchAt (d : Pipe) : record r k (hit i) d = history i d :=
      (span.same d).trans (atCut d)
    rw [h.clock.next]
    constructor
    · refine prior.appendPhysical (prior.frames.advance ?_) ?_ ?_
      · intro d
        rw [matchAt]
        exact (h.pre i hi d).kept (h.post i hi d) (h.frame i hi d)
      · intro j lo lt
        rw [show j = hit i by omega,h.clock.event]
        intro d
        unfold written read
        rw [matchAt]
        have step := (h.pre i hi d).changes (h.post i hi d) (history i d)
        exact ⟨step.1.trans (h.action i hi d).1,step.2.trans (h.action i hi d).2⟩
      · intro j lo lt flag
        rw [show j = hit i by omega,h.clock.event] at flag
        rw [show j = hit i by omega]
        exact h.passive i hi flag
    · intro d
      rw [record,matchAt,h.next i hi d]
      exact (h.pre i hi d).step (h.post i hi d) _

end Clocked
end JobChannel.HTTPS.Agent.Pipes
