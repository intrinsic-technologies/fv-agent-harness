import Kernel.Proofs.UserCopyRunPart

namespace Kernel.Proofs.Direct.UserCopy.Bulk
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Progress (wr : Bool) (i : Fin 16) (va k q len s ret : Addr) (x : View)
    (j : Nat) (y : View) : Prop extends
    Cursors s (ptr wr va k j) (ptr wr k va j) (len-bump j) y where
  pc : y.pc = loopPC wr
  slot : memLoad y.ram (s+12) 32 = BitVec.ofNat 32 i.val
  code : memLoad y.ram (s+16) 64 = 0
  words : Words (s+24) ret x y.ram
  frame : Frame (saved wr i q len s) x.ram y.ram
  bytes : Bytes wr x.ram y.ram i va q j
  keep : ∀ a, ¬ scratch s a → (peek x.ram a).isSome → (peek y.ram a).isSome

structure Space (s : Addr) : Prop where
  lo : 0x1220010 ≤ s.toNat
  hi : s.toNat+80 ≤ 0x123fff8
  sub : (s-16).toNat+16 = s.toNat

variable {m : Ram} {i : Fin 16} {wr : Bool} {va k q len s ret p a : Addr}
variable {j : Nat} {P D : Addr → Prop} {x y z : View}

theorem Space.low (u : Space s) : (s-16).toNat + 96 ≤ 2^32 := by
  have := u.hi
  have := u.sub
  omega

theorem Space.stack (u : Space s) : Inside Workspace s 80 := by
  have := u.lo
  have := u.hi
  exact ⟨by omega,by omega,fun a l t => by unfold Workspace; omega⟩

theorem Space.locals (u : Space s) (b : Buffers P D wr i k q len s m)
    (ha : Window s.toNat 80 a) : offCall s a ∧ ¬ dest wr i q len.toNat a := by
  have := u.hi
  have := u.sub
  unfold Window at ha
  refine ⟨by unfold offCall Window; omega,?_⟩
  intro mem
  cases wr
  · exact b.spillOff mem (by unfold Window; omega)
  · have := slot_high (i := i) (a := a) mem
    omega

theorem Space.pages (u : Space s) (b : Buffers P D wr i k q len s m)
    (a : Addr) (ha : SlotInit.pages i a) : saved wr i q len s a := by
  have bound := BootPT.slot_bounds i
  have := u.hi
  have := u.sub
  have hp := ha
  unfold SlotInit.pages Window at hp
  refine ⟨by unfold scratch Window; omega,?_⟩
  intro mem
  cases wr
  · exact (b.fixed rfl a mem).2 ha
  · have := slot_high (i := i) (a := a) mem
    have upper : (c6iMetalLayout.slotPml4 i).toNat + 0x48000 ≤ 0x2090000 := bound.2
    omega

theorem Space.layout (u : Space s) (b : Buffers P D wr i k q len s m)
    (a : Addr) (ha : UserMap.layoutArea a) : saved wr i q len s a := by
  have := u.lo
  have := u.sub
  have hp := ha
  unfold UserMap.layoutArea Window at hp
  refine ⟨by unfold scratch Window; omega,?_⟩
  intro mem
  cases wr
  · exact (b.fixed rfl a mem).1 ha
  · have := slot_high (i := i) (a := a) mem
    omega

theorem Progress.first (r : Ready wr i s ret x y) (start : user wr x = va)
    (arg : user (!wr) x = k) (size : x.regs[1] = len) :
    Progress wr i va k q len s ret x 0 y := by
  subst va k len
  refine ⟨?_,r.pc,r.slot,r.code,r.words,r.frame.mono (fun _ h => h.1),?_,?_⟩
  · cases wr <;> simpa [ptr,user,vaOf,bump] using r.toCursors
  · intro l lt; omega
  · intro a ha
    rw [r.frame _ ha]
    exact id

theorem Progress.buffers (g : Progress wr i va k q len s ret x j y) (u : Space s)
    (b : Buffers P D wr i k q len s x.ram) : Buffers P D wr i k q len s y.ram :=
  b.retain u.low (b.tree.frame (g.frame.mono (u.pages b))) g.keep

theorem outside_scratch (h : ¬ scratch s a) : offCall s a := by
  unfold scratch Window at h
  unfold offCall Window
  omega

theorem advance_ptr (wr : Bool) (a b : Addr) (j n : Nat) :
    ptr wr a b j + bump n = ptr wr a b (j+n) := by
  rw [ptr,BitVec.add_assoc,bump_add]; rfl

theorem advance_len (len : Addr) (j n : Nat) (fit : j+n ≤ len.toNat) :
    len-bump j-bump n = len-bump (j+n) := by
  have left := remaining (show j ≤ len.toNat by omega)
  have right := remaining (show n ≤ (len-bump j).toNat by omega)
  apply BitVec.eq_of_toNat_eq
  rw [right,left,remaining fit,Nat.sub_sub]

theorem Progress.next (g : Progress wr i va k q len s ret x j y)
    (u : Space s) (b : Buffers P D wr i k q len s x.ram) (span : Span m wr i va len)
    (c : Piece x.ram i va len j (amount va len j) p)
    (step : Step wr s (ptr wr va k j) (ptr wr k va j) (len-bump j)
      (vaOf wr p (q+bump j)) (vaOf wr (q+bump j) p) y z) :
    Progress wr i va k q len s ret x (j+amount va len j) z := by
  have cur := step.toCursors
  have fr := step.frame
  have copy := step.copied
  rw [taken,advance_ptr,advance_ptr,advance_len _ _ _ c.fit] at cur
  rw [taken] at fr copy
  have locals : Frame (Window s.toNat 80) y.ram z.ram := by
    refine fr.mono ?_
    intro a ha
    have ok := u.locals b ha
    exact ⟨ok.1,fun h => ok.2 (c.output b _ h)⟩
  have inside : Inside (Window s.toNat 80) s 80 :=
    ⟨u.stack.1,u.stack.2.1,fun _ l t => ⟨l,t⟩⟩
  refine ⟨cur,step.pc,(locals.load (n := 32) (inside.sub 12 4 (by decide))).trans g.slot,
    (locals.load (n := 64) (inside.sub 16 8 (by decide))).trans g.code,?_,?_,
    c.extend b span u.low g.frame g.bytes fr copy,?_⟩
  · apply g.words.frame (u.stack.sub 24 56 (by decide))
    have := u.hi
    have eq : (s+24).toNat = s.toNat+24 := addr_sum _ 24 (by omega)
    refine locals.mono ?_
    intro a ha
    unfold Window at *
    omega
  · exact g.frame.trans (fr.mono fun _ ha =>
      ⟨outside_scratch ha.1,fun h => ha.2 (c.output b _ h)⟩)
  · exact fun a ha mem => step.keep a (outside_scratch ha) (g.keep a ha mem)

end Kernel.Proofs.Direct.UserCopy.Bulk
