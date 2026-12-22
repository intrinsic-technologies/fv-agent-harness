import Kernel.Proofs.FxStateRequest
import Kernel.Proofs.FxStateSlot
import Kernel.Proofs.FxStateWrite
import Kernel.Proofs.ByteFrame

namespace Kernel.Proofs.Direct.FxState.Save
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware Schedule.SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option backward.isDefEq.lazyWhnfCore false

def region (i : Fin 16) := Window (slot i).toNat 512

theorem region_bounds (i : Fin 16) {p : Addr} (hp : region i p) :
    0x20d210 ≤ p.toNat ∧ p.toNat < 0x62a9f0 := by
  have := slot_bounds i
  unfold region Window at hp
  omega

theorem region_workspace (i : Fin 16) {p : Addr} (hp : region i p) : Workspace p :=
  .inl (region_bounds i hp)

theorem region_tables (i : Fin 16) {p : Addr} (hp : BootPT.area p) : ¬region i p := by
  intro h
  have := region_bounds i h
  unfold BootPT.area at hp
  omega

theorem region_part (i : Fin 16) (d n : Nat) (fits : d+n ≤ 512) :
    Inside (region i) (slot i + BitVec.ofNat 64 d) n := by
  have h := slot_part i d n fits
  refine ⟨h.1,h.2.1,?_⟩
  intro p lo hi
  have := slot_bounds i
  have sum := addr_sum (slot i) d (by omega)
  unfold region Window
  omega

def stValue (s : BusCpu) (j : Int) : BitVec 80 :=
  s.FP87[fprIndex (fswTop s.FP87_Status + BitVec.ofInt 3 j)]

def xmmValue (s : BusCpu) (j : Int) : BitVec 128 :=
  Runtime.sliceInclusive s.ZMM[xmReg j] 127 0

def field (i : Fin 16) (k : Int) (s : BusCpu) : Write :=
  let a := (request (slot i) k).offset
  if k == 2 then .store a s.FP87_Control
  else if k == 3 then .store a s.FP87_Status
  else if k == 4 then .store a (Runtime.concatBits (leftSize := 8) (rightSize := 8)
    (Runtime.sliceInclusive reserved 44 37) (pack s.FP87_Tag_Word))
  else if k == 5 then .store a (Runtime.concatBits (leftSize := 5) (rightSize := 11)
    (Runtime.sliceInclusive reserved 36 32) s.FP87_FOP)
  else if k == 6 then .store a s.FP87_FIP
  else if k == 7 then .store a s.FP87_FDP
  else if k < 10 then .none
  else if k ≤ 17 then .store a (stValue s (k-10))
  else if k == 18 then .store a s.FXSAVE_MXCSR_Mask
  else if k == 19 then .store a s.MXCSR
  else .store a (xmmValue s (k-20))

def permitted (i : Fin 16) : Write → Prop
  | .none => True
  | .store (n := n) a _ =>
    Inside (region i) a (n/8) ∧ (n = 16 ∨ n = 32 ∨ n = 64 ∨ n = 80 ∨ n = 128)

theorem permitted_allowed {i : Fin 16} {d : Write} (h : permitted i d) : d.allowed := by
  cases d with
  | none => trivial
  | store a v => exact h.1.mono (fun _ => region_workspace i)

private theorem classify (i : Fin 16) (s : BusCpu) (j : Fin 36) :
    field i j.val s = .none ∨
      ((width j.val = 16 ∨ width j.val = 32 ∨ width j.val = 64 ∨ width j.val = 80 ∨
        width j.val = 128) ∧ ∃ v : BitVec (width j.val),
          field i j.val s = .store (slot i + BitVec.ofNat 64 (offset j.val)) v) := by
  finite_cases j <;> first
    | exact .inl rfl
    | exact .inr ⟨by decide,_,rfl⟩

theorem field_ok (i : Fin 16) (k : Int) (s : BusCpu) (hk : 0 ≤ k ∧ k ≤ 35) :
    permitted i (field i k s) := by
  have fits := (requests (slot i) k hk).2.2.2
  let j : Fin 36 := ⟨k.toNat,by omega⟩
  have e : k = (j.val : Int) := by dsimp [j]; omega
  rw [e] at fits ⊢
  rcases classify i s j with h | ⟨hn,v,h⟩
  · rw [h]; trivial
  · rw [h]
    exact ⟨region_part i _ _ (Nat.le_trans fits (by decide)), hn⟩

def issue (s : BusCpu) : Write → BusCpu
  | .none => s
  | .store a v => {dataAccess s "store" with external := memStore s.external a v}

def step (i : Fin 16) (k : Int) (s : BusCpu) := issue s (field i k s)

variable [inst : Bindings] {s : BusCpu} {seg : Segment} {i : Fin 16} {a : Addr} {n : Nat}

structure Ready [bindings : Bindings] (s : BusCpu) (seg : Segment) : Prop where
  core : Schedule.SlotCore bindings s
  present : Present s.external.ram
  flat : ∀ a, SegAccess seg a a

theorem Ready.writable (h : Ready s seg) (inside : Inside (region i) a n) :
    DataWritable s a n :=
  ⟨inside.1,⟨inside.2.1,fun j hj => h.present _ (.inl (region_workspace i (inside.byte j hj)))⟩,
    inside.apart (fun _ => region_tables i)⟩

theorem Ready.store (h : Ready s seg) {v : BitVec n} (hp : permitted i (.store a v)) :
    (Logical_Mem_Write (size := n) seg a v .Normal_Alignment false false .Memory_Type_Unknown false).run s =
      (.ok (),issue s (.store a v)) := by
  have w := h.writable hp.1
  have hn := hp.2
  by_cases hw : n = 80
  · subst n
    exact write80 h.core (h.flat a) w v
  · exact logicalMemWrite_run_seg_align s h.core seg a a (h.flat a) n (by omega) v
      .Normal_Alignment (AlignmentOk.normal _ _) w.low w.mem

theorem Ready.next (h : Ready s seg) {d : Write} (hp : permitted i d) :
    Ready (issue s d) seg := by
  cases d with
  | none => exact h
  | store a v =>
    have w := h.writable hp.1
    exact ⟨h.core.transfer rfl (bus_store_frame _ a v w.safe),
      fun p hi => BusMemory.store_present _ a v p (h.present p hi),h.flat⟩

end Kernel.Proofs.Direct.FxState.Save
