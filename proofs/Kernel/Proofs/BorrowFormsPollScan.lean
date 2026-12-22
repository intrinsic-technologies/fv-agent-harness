import Kernel.Proofs.BorrowFormsPollLocals

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.Schedule (procAddr)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {i : Fin 16} {t ret : Addr} {m n : Ram} {x y z u : View}

def pollFrame (i : Fin 16) (t p : Addr) : Prop :=
  offStack t p ∧ ¬ Window (deadlineAddr i).toNat 8 p

structure Saved (i : Fin 16) (t ret : Addr) (x : View) (m : Ram) : Prop where
  words : Direct.UserCopy.Words (t-48) ret x m
  args : Arguments t x m
  clock : ∃ tick, deadline i m = deadlineValue i x.ram (timeout x) tick
  frame : Frame (pollFrame i t) x.ram m

structure AtScan (i : Fin 16) (t ret : Addr) (x y : View) : Prop extends Saved i t ret x y.ram where
  pc : y.pc = if count x = 0 then 0x20886a else 0x20877c
  sp : y.regs[4] = t-344
  bp : y.regs[5] = t-8
  index : count x ≠ 0 → y.regs[12] = 0
  size : y.regs[13] = count x
  proc : y.regs[14] = procAddr i
  ready : y.regs[15] = 0
  contents : Direct.UserCopy.Bulk.Bytes false x.ram y.ram i (buffer x) (t-344) (bytes x).toNat

theorem Stack.shift368 (st : Stack t) : (t-368).toNat = t.toNat-368 :=
  st.down 368 (by decide)

theorem Stack.field (st : Stack t) (i : Fin 16) {off k : Nat} (fit : off+k ≤ 912) :
    Inside (offStack t) (fieldAddr i off) k := by
  unfold Inside
  rw [field_nat i (by omega)]
  have := st.lo
  refine ⟨by omega,by omega,?_⟩
  intro p _ hp
  unfold offStack Window
  omega

theorem Stack.mhz (st : Stack t) (fr : Frame (offStack t) m n) :
    Direct.NanoTime.mhz n = Direct.NanoTime.mhz m := by
  refine fr.load (a := 0x20d200) (n := 64) ⟨by decide,by decide,?_⟩
  intro p _ hp
  have := st.lo
  change p.toNat < 0x20d200 + 8 at hp
  unfold offStack Window
  omega

theorem Stack.boot (st : Stack t) (fr : Frame (offStack t) m n) :
    Direct.NanoTime.boot n = Direct.NanoTime.boot m := by
  refine fr.load (a := 0x629968) (n := 64) ⟨by decide,by decide,?_⟩
  intro p _ hp
  have := st.lo
  change p.toNat < 0x629968 + 8 at hp
  unfold offStack Window
  omega

theorem Stack.state (st : Stack t) (fr : Frame (offStack t) m n) (i : Fin 16) :
    memLoad n (fieldAddr i 688) 32 = memLoad m (fieldAddr i 688) 32 :=
  fr.load (st.field i (by decide))

theorem Stack.value_eq (st : Stack t) (fr : Frame (offStack t) m n)
    (i : Fin 16) (time tick : Addr) :
    deadlineValue i n time tick = deadlineValue i m time tick := by
  have eq : deadline i n = deadline i m :=
    fr.load (n := 64) (st.field i (off := 768) (by decide))
  unfold deadlineValue sampleTime
  rw [st.state fr i,eq,st.mhz fr,st.boot fr]

theorem Stack.deadlineLocals (st : Stack t) (i : Fin 16) (fr : Frame (apartLocals t) m n) :
    deadline i n = deadline i m := by
  apply fr.load (n := 64)
  unfold Inside deadlineAddr
  rw [field_nat i (by decide)]
  have := st.lo
  exact ⟨by omega,by omega,fun _ _ _ => by unfold apartLocals Window; omega⟩

def unchangedSetup (i : Fin 16) (t p : Addr) := clockFrame i t p ∧ apartLocals t p

theorem Stack.setup_outside (st : Stack t) {p : Addr} (hp : pollFrame i t p) :
    unchangedSetup i t p := by
  have := st.lo
  refine ⟨⟨?_,hp.2⟩,?_⟩
  · rw [st.shift368]
    have h := hp.1
    unfold offStack Window at h
    unfold Window
    omega
  · have h := hp.1
    unfold offStack Window at h
    unfold apartLocals Window
    omega

theorem Stack.setup_words (st : Stack t) (fr : Frame (unchangedSetup i t) m n) :
    Frame (Window (t-48).toNat 56) m n := by
  apply fr.mono
  intro p hp
  have := st.lo
  rw [st.shift48] at hp
  unfold Window at hp
  unfold unchangedSetup clockFrame apartLocals deadlineAddr Window
  rw [st.shift368,field_nat i (by decide)]
  omega

theorem Stack.setup_array (st : Stack t) (fr : Frame (unchangedSetup i t) m n) :
    Frame (Window (t-344).toNat 256) m n := by
  apply fr.mono
  intro p hp
  have := st.lo
  rw [st.shift344] at hp
  unfold Window at hp
  unfold unchangedSetup clockFrame apartLocals deadlineAddr Window
  rw [st.shift368,field_nat i (by decide)]
  omega

theorem Loaded.array (h : Loaded i t ret x y) (st : Stack t) (small : (count x).toNat ≤ 32)
    (fr : Frame (Window (t-344).toNat 256) y.ram m) :
    Direct.UserCopy.Bulk.Bytes false x.ram m i (buffer x) (t-344) (bytes x).toNat := by
  intro j hj
  obtain ⟨p,map,byte⟩ := h.contents j hj
  have bound : (bytes x).toNat ≤ 256 := (bytes_bound _ small).2
  have area : Inside (Window (t-344).toNat 256) (t-344) 256 :=
    ⟨st.array.1,st.array.2.1,fun _ lo hi => ⟨lo,hi⟩⟩
  exact ⟨p,map,(fr _ (area.byte j (by omega))).trans byte⟩

theorem Loaded.prepared (h : Loaded i t ret x y) (st : Stack t) (small : (count x).toNat ≤ 32)
    (clock : Timed i t y z) (init : Start i t x z u) : AtScan i t ret x u := by
  have localFrame : Frame (apartLocals t) z.ram u.ram := by
    rw [init.memory]
    exact st.locals_frame _ _
  have fr : Frame (unchangedSetup i t) y.ram u.ram :=
    (clock.frame.mono fun _ hp => hp.1).trans (localFrame.mono fun _ hp => hp.2)
  refine ⟨⟨UserCopy.Words.frame h.words st.saves (st.setup_words fr),?_,?_,?_⟩,init.pc,
    init.sp,init.bp,init.index,init.size,init.proc,init.ready,h.array st small (st.setup_array fr)⟩
  · rw [init.memory]
    exact st.arguments _ _
  · obtain ⟨tick,c⟩ := clock.value
    refine ⟨tick,?_⟩
    rw [st.deadlineLocals i localFrame,c,h.r12,st.value_eq h.frame]
  · exact (h.frame.mono fun _ hp => hp.1).trans (fr.mono fun _ hp => st.setup_outside hp)

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
