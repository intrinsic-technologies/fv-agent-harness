import Kernel.Proofs.UserCopyRunStrFrame

namespace Kernel.Proofs.Direct.UserCopy.Str
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Caller (i : Fin 16) (s ret : Addr) (x : View) : Prop extends Bounds i s x where
  pc : x.pc = 0x205db0
  sp : x.regs[4] = s+56
  area : Inside Workspace s 64
  fetch : memLoad x.ram (s+56) 64 = ret
  target : ret.toNat < 2^30
  proc : x.regs[7] = Transport.proc .pinned i
  output : Inside Workspace x.regs[6] x.regs[1].toNat

structure Running (i : Fin 16) (s ret : Addr) (x : View) (j : Nat) (y : View) : Prop extends
    Live i s (bump j) x y, State i s ret x j y.ram where
  pc : y.pc = 0x205df0
  nonzero : Nonzero i x j

inductive Outcome (i : Fin 16) (x : View) : Nat → Addr → Prop
  | nul (j : Nat) (lt : j < x.regs[1].toNat) (before : Nonzero i x j)
      (zero : byte i x j = 0) : Outcome i x (j+1) (bump j)
  | full (all : Nonzero i x x.regs[1].toNat) : Outcome i x x.regs[1].toNat 0xffffffffffffffea
  | miss (j : Nat) (lt : j < x.regs[1].toNat) (before : Nonzero i x j)
      (absent : pa i x j = 0) : Outcome i x j 0xfffffffffffffff2

structure Post (i : Fin 16) (s ret : Addr) (x y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = s+64
  bx : y.regs[3] = x.regs[3]
  bp : y.regs[5] = x.regs[5]
  r12 : y.regs[12] = x.regs[12]
  r13 : y.regs[13] = x.regs[13]
  r14 : y.regs[14] = x.regs[14]
  r15 : y.regs[15] = x.regs[15]
  frame : Frame (outside s x x.regs[1].toNat) x.ram y.ram
  keep : ∀ a, ¬ scratch s a → (peek x.ram a).isSome → (peek y.ram a).isSome
  result : ∃ n, Prefix i s x n y.ram ∧ Outcome i x n y.regs[0]

variable {i : Fin 16} {s ret : Addr} {x y z : View} {j : Nat} {m : Ram}

theorem Prefix.keep (h : Prefix i s x j m) (b : Bounds i s x)
    (a : Addr) (off : ¬ scratch s a) (present : (peek x.ram a).isSome) : (peek m a).isSome := by
  by_cases inside : Window x.regs[6].toNat j a
  · let l := a.toNat-x.regs[6].toNat
    have lt : l < j := by unfold Window at inside; unfold l; omega
    have eq : x.regs[6]+bump l = a := by
      apply BitVec.eq_of_toNat_eq
      rw [b.addr (Nat.lt_of_lt_of_le lt h.le)]
      exact Nat.add_sub_of_le inside.1
    have get := (h.bytes l lt).2.2
    rw [eq] at get
    rw [get]
    rfl
  · rw [h.frame a ⟨off,inside⟩]
    exact present

theorem Prefix.fullFrame (h : Prefix i s x j m) :
    Frame (outside s x x.regs[1].toNat) x.ram m :=
  h.frame.mono fun _ a => ⟨a.1,fun w => a.2 ⟨w.1,Nat.lt_of_lt_of_le w.2 (Nat.add_le_add_left h.le _)⟩⟩

theorem State.store (h : State i s ret x j m) (b : Bounds i s x) (lt : j < x.regs[1].toNat)
    (ne : pa i x j ≠ 0) :
    State i s ret x (j+1) (memStore m (x.regs[6]+bump j) (byte i x j).toBitVec) := by
  have atEq := b.addr lt
  have rd := h.read b lt ne
  have old (a : Addr) (diff : a.toNat ≠ x.regs[6].toNat+j) :
      peek (memStore m (x.regs[6]+bump j) (byte i x j).toBitVec) a = peek m a :=
    PrepCopy.kept _ _ _ _ (by omega)
  refine h.frameAfter b ⟨lt,?_,?_⟩ ?_
  · intro a ha
    have outside := ha.2
    unfold Window at outside
    exact (old a (by omega)).trans (h.frame a ⟨ha.1,by unfold Window; omega⟩)
  · intro l hl
    by_cases eq : l = j
    · subst l
      refine ⟨h.address b lt ne,rd.1,?_⟩
      rw [← rd.2.2,PrepCopy.stored,rd.2.1]
      rfl
    · have prev := h.bytes l (by omega)
      refine ⟨prev.1,prev.2.1,(old _ ?_).trans prev.2.2⟩
      rw [b.addr (by omega)]
      omega
  · intro a ha
    have := b.spill
    have := b.sub
    unfold Separate at *
    unfold Window at ha
    exact old a (by omega)

theorem Nonzero.next (h : Nonzero i x j) (nz : byte i x j ≠ 0) : Nonzero i x (j+1) := by
  intro l hl
  by_cases eq : l = j
  · exact eq.symm ▸ nz
  · exact h l (by omega)

theorem Caller.enter (h : Caller i s ret x) (ne : x.regs[1] ≠ 0) :
    Cert (12+8) x (Running i s ret x 0) := by
  refine (start h.pc h.sp h.area).bind ?_
  intro y a
  refine (begin_loop a ne h.proc).weaken ?_
  rintro z ⟨pc,live,mem⟩
  have sub := h.toBounds.sub
  have fr : Frame (outside s x 0) x.ram z.ram := by
    rw [mem,a.mem]
    refine (frame h.area x).mono ?_
    intro p hp
    have := hp.1
    unfold scratch Window at this
    unfold Window
    omega
  refine ⟨live,⟨⟨Nat.zero_le _,fr,fun _ lt => by omega⟩,?_,?_⟩,pc,fun _ lt => by omega⟩
  · rw [mem,a.mem,localFrame,word64_at]
  · rw [mem,a.mem]
    exact words h.area h.fetch

theorem Caller.returned {v : Addr} (h : Caller i s ret x) (state : State i s ret x j y.ram)
    (r : Leave s v y z) (out : Outcome i x j v) : Cert 8 z (Post i s ret x) := by
  refine (back r h.area h.target state.words).weaken ?_
  rintro w ⟨c,code,mem⟩
  refine ⟨c.pc,c.sp,c.bx,c.bp,c.r12,c.r13,c.r14,c.r15,?_,?_,j,?_,?_⟩
  · rw [mem]; exact state.fullFrame
  · rw [mem]; exact state.keep h.toBounds
  · rw [mem]; exact state.toPrefix
  · rw [code]; exact out

end Kernel.Proofs.Direct.UserCopy.Str
