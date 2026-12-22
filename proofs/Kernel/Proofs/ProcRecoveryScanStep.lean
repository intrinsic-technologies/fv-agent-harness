import Kernel.Proofs.ProcRecoveryScanFold
import Kernel.Proofs.ProcRecoveryScanBranches

namespace Kernel.Proofs.Direct.ProcRecovery.Scan
open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Next (s src info entry : Addr) (n : BitVec 16) (i : Nat) (b : Acc)
    (m : Ram) (y : View) : Prop where
  next : successor s src info n i y
  fixed : Fixed s src entry n y.ram
  values : Values s b y.ram
  frame : Frame (outside s) m y.ram

variable {s src info entry ret : Addr} {x y z w : View} {n : BitVec 16} {i : Nat}
  {a b : Acc}

theorem resume (stack : Inside Workspace s 160) (r : Folded s src info i b x y)
    (l : Fixed s src entry n x.ram) (hi : i < n.toNat) (small : n.toNat ≤ 16) :
    Cert 15 y (Next s src info entry n i b x.ram) := by
  have f : Frame (fun p => ¬ totals s p) x.ram y.ram := by
    rw [r.mem]
    exact recorded_frame stack
  have keep : Frame (outside s) x.ram y.ram := by
    refine f.mono ?_
    intro p h
    unfold outside Window at h
    unfold totals Window
    omega
  have fixed : Fixed s src entry n y.ram := by
    refine l.frame stack (f.mono ?_)
    intro p h
    unfold saved Window at h
    unfold totals Window
    omega
  have values : Values s b y.ram := by rw [r.mem]; exact recorded_values stack
  have st : Inside Inputs s 160 := stack.mono fun _ => .inl
  refine (reload (bad := false) st r.toWaiting r.pc r.code fixed).bind (m := 10) ?_
  rintro z ⟨a,mem⟩
  refine (advance a hi small).weaken fun _ q => ⟨q.1,?_,?_,?_⟩
  · rw [q.2,mem]; exact fixed
  · rw [q.2,mem]; exact values
  · rw [q.2,mem]; exact keep

theorem fold (stack : Inside Workspace s 160) (c : Loaded s src info i x y)
    (l : Fixed s src entry n x.ram) (v : Values s a x.ram)
    (hi : i < n.toNat) (small : n.toNat ≤ 16) :
    Cert 31 y (Next s src info entry n i (a.update entry x.ram i) x.ram) := by
  have fixed := l.frame stack (c.frame.mono fun _ h => .inr (.inl h))
  have vals := v.frame stack (c.frame.mono fun _ h => .inr (.inr h))
  refine (mark stack c fixed vals).bind (m := 21) fun _ r => ?_
  refine (finishMark stack c.toWaiting vals r).bind (m := 15) fun _ d => ?_
  exact (resume stack d fixed hi small).weaken fun _ q =>
    ⟨q.next,q.fixed,q.values,(c.frame.mono fun _ => Or.inl).trans q.frame⟩

theorem loadRow (h : Validate.Caller s ret src info w) (c : Head s src info n i x)
    (l : Fixed s src entry n x.ram) (v : Values s a x.ram)
    (hi : i < n.toNat) (small : n.toNat ≤ 16) (load : phType x.ram (phAt i) = 1)
    (valid : PhdrValid x.ram (phAt i) (elfSrcSize x.ram src)) :
    Cert 82 x (Next s src info entry n i (a.update entry x.ram i) x.ram) := by
  have lt : i < 16 := by omega
  refine (dispatch c lt (by rw [load]; decide) (by rw [load]; decide)).bind
    (m := 74) fun y r => ?_
  have pc : y.pc = 0x2060b0 := by rw [r.ip,ite_eq_left load]
  rw [← r.mem] at valid l v ⊢
  refine (accepted h r.toCursor pc lt valid).bind (m := 41) fun _ ok => ?_
  exact (fetch h.low h.high ok lt).bind (m := 31) fun _ d => fold h.localArea d l v hi small

end Kernel.Proofs.Direct.ProcRecovery.Scan
