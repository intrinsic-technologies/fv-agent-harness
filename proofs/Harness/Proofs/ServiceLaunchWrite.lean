import Harness.Proofs.ServiceLaunchValidate
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Launch.Machine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

open Kernel.Spec.Elf

variable [DataModel σ] {ra : Word} {p file : ByteArray} {n : Nat}

structure Pending (s t : X86.State σ) (ra : Word) (p : ByteArray) : Prop where
  path : StartupPath s t
  frame : Frame t 0x198d 1 [gpr s 5,ra]
  code : CodeIn (codeRange (pcAt 0x198d) [0x0f,0x05]) t
  number : gpr t 0 = 36
  buffer : gpr t 7 = keyAddr
  dst : gpr t 2 = dstAddr
  sp : stackPtr t + 8 = stackPtr s
  dist : (stackPtr t).toNat + 8 = (stackPtr s).toNat
  kept : ∀ r ∈ preserved, r ≠ 5 → gpr t r = gpr s r
  delta : Delta s t (stackPtr s).toNat
  clear : Contains t.external srcAddr 4096 (fun _ => 0)
  empty : Contains t.external keyAddr 1024 (fun _ => 0)
  mac : Contains t.external dstAddr 6 (fun i => baByte p (1056+i))
  pad : PadUnchanged s t
  space : WritableRange t keyAddr 1024

/-- The two states are supplied by the kernel execution. This records only the
user-visible projection of that execution. A failed read may have copied a
prefix, which the failure path must scrub. -/
structure ReadResult (s t : X86.State σ) (file : ByteArray) : Prop where
  ready : ReadyToStep t
  rip : t.RIP = pcAt 0x198f
  sp : stackPtr t = stackPtr s
  saved : Kept s t
  dst : gpr t 2 = gpr s 2
  change : Binary.Change s t keyAddr.toNat (keyAddr.toNat + 1024)
  count : (1 ≤ (gpr t 0).toNat ∧ (gpr t 0).toNat ≤ 1024) ↔
    (1 ≤ file.size ∧ file.size ≤ 1024)
  copy : 1 ≤ file.size ∧ file.size ≤ 1024 →
    (gpr t 0).toNat = file.size ∧ FileBytes t file ∧
    Binary.Change s t keyAddr.toNat (keyAddr.toNat + file.size)

variable [Separate σ] [StackModel σ]

theorem request (v : Validated s t ra p) (yes : Page.network p = true)
    (input : Inputs s p) (high : srcEnd + 16 ≤ (stackPtr s).toNat) : ∃ u, Pending s u ra p := by
  have pos := v.frame
  rw [yes] at pos
  obtain ⟨a,ha,ga⟩ := at196f (beginCursor (pos.site consumePin))
  have sp : stackPtr a = stackPtr t := by change gpr a 4 = _; rw [ga]; rfl
  have ptr : gpr a 7 = keyAddr := by rw [ga,v.dst]; rfl
  have room : WritableRange a keyAddr 1024 :=
    ((input.dest.move v.delta.change).move (Binary.Change.still (lo := 0) (hi := 0) ha.mem)).slice
      (i := 12) (j := 1024) (by decide) (by decide)
  obtain ⟨b,wb,pb,kb,db,empty⟩ := keyClear (pos.advance ha sp) ptr room
    (by rw [sp,v.sp]; omega)
  have back : stackPtr b = stackPtr s := (kb 4 (by decide)).trans (sp.trans v.sp)
  obtain ⟨u,wu,pu,du,su,dist,ku,nr,code⟩ := saveFrame pb (by rw [back]; exact high)
  rw [back] at du su dist
  have same (j : Reg) (ok : j = 2 ∨ j ∈ preserved) : gpr b j = gpr t j := by
    have safe : ∀ r : Reg, r = 2 ∨ r ∈ preserved → r ≠ 7 ∧ r ∉ ([0] : List Reg) := by decide
    obtain ⟨ne,free⟩ := safe j ok
    rw [kb j free,ga,setReg,ite_eq_right ne]
  have kept (j : Reg) (hj : j ∈ preserved) : gpr b j = gpr s j := by
    exact (same j (.inr hj)).trans (v.kept j hj)
  rw [kept 5 (by decide)] at pu
  have above : srcEnd ≤ (stackPtr s).toNat-8 := by omega
  have delta := (v.delta.join (.same ha.mem)).join
    (Delta.dest db (by decide) (by decide) (by omega))
  have change := delta.join (.stack (du.expand (by omega) (Nat.le_refl _)) high)
  have cut : Binary.Change t b keyAddr.toNat (keyAddr.toNat+1024) :=
    (Binary.Change.still ha.mem).then db
  refine ⟨u,v.path.join (ha.route.join (wb.join wu)),pu,code,nr,
    by rw [ku 7 (by decide),kb 7 (by decide),ptr],
    by rw [ku 2 (by decide),same 2 (.inl rfl),v.dst],
    su,dist,?_,change,?_,?_,?_,?_,(room.move db).move du⟩
  · intro j hj ne
    have safe : ∀ r ∈ preserved, r ≠ 5 → r ∉ ([0,4,5] : List Reg) := by decide
    rw [ku j (safe j hj ne),kept j hj]
  · exact (v.clear.next cut (.inr (by decide)) (by decide)).next du (.inl above) (by decide)
  · exact empty.next du (.inl (Nat.le_trans (by decide) above)) (by decide)
  · exact (v.mac.next cut (.inl (by decide)) (by decide)).next du
      (.inl (Nat.le_trans (by decide) above)) (by decide)
  · intro i lo hi
    have addr := input.dest.address (i := i) (by omega)
    have low : (bump dstAddr i).toNat < keyAddr.toNat := by
      rw [addr]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) (by decide)
    rw [du.other _ (.inl (Nat.lt_of_lt_of_le low (Nat.le_trans (by decide) above))),
      cut.other _ (.inl low),v.pad _ lo hi]

structure Rejected (s t : X86.State σ) (ra : Word) : Prop where
  path : StartupPath s t
  ready : ReadyToStep t
  rip : t.RIP = ra
  sp : stackPtr t = stackPtr s + 8
  kept : Kept s t
  flag : dword t 0 = 0
  change : Binary.Change s t dstAddr.toNat (dstAddr.toNat+1036)
  empty : Contains t.external dstAddr 1036 (fun _ => 0)

theorem reject (h : Frame s 0x1a08 n [(pcAt 0x49b8)]) (limit : (pcAt 0x49b8).toNat < memoryLimit σ)
    (dst : gpr s 2 = dstAddr) (space : WritableRange s dstAddr 1036)
    (high : srcEnd ≤ (stackPtr s).toNat) : ∃ t, Rejected s t (pcAt 0x49b8) := by
  obtain ⟨a,ha,ga⟩ := at1a08 (beginCursor (h.site consumePin))
  have sp : stackPtr a = stackPtr s := by change gpr a 4 = _; rw [ga]; rfl
  obtain ⟨b,wb,pb,kb,db,empty⟩ := rejectClear (h.advance ha sp)
    (by rw [ga]; exact dst) (space.move (.still (lo := 0) (hi := 0) ha.mem))
    (by rw [sp]; exact high)
  obtain ⟨t,last⟩ := ret (pb.site consumePin) pb.bank.used.1
    (by rw [pb.bank.top]; exact limit) rfl rfl
  have edge := recordStep (pb.site consumePin)
    (ret_effect_step_data (pcAt 0x1a1c)) (ret_effect_exact_data (pcAt 0x1a1c))
    ⟨⟨pb.rip,pb.bank.used.1⟩,by rw [pb.bank.top]; exact limit⟩ last.step (last.rip.trans pb.bank.top)
  have before : Kept s b := by
    intro j hj
    have safe : ∀ j ∈ preserved, j ∉ ([1] : List Reg) ∧ j ≠ 0 := by decide
    obtain ⟨off,ne⟩ := safe j hj
    rw [kb j off,ga,setReg,ite_eq_right ne]
  exact ⟨t,ha.route.join (wb.join (.cons (by rw [Member,pb.rip]; decide) edge (.still last.mem) (.nil _))),
    last.ready,last.rip.trans pb.bank.top,
    by rw [last.rsp,show stackPtr b = stackPtr a from kb 4 (by decide),sp],
    thenKept before (singleKept last.keep),
    by rw [dword,last.keep 0 (by decide),kb 0 (by decide),ga,BitVec.xor_self]; rfl,
    ((Binary.Change.still ha.mem).then db).then (.still last.mem),
    by rw [last.mem]; exact empty⟩

end JobChannel.HTTPS.Agent.ServiceElf.Launch.Machine
