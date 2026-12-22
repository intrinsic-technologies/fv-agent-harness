import Harness.Proofs.ServiceLaunchWrite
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

variable {ra x : Word} {p : ByteArray} {v : Page.Launch}

structure AccessReady (s t : X86.State σ) (v : Page.Launch) : Prop where
  mac : Resident t.external dstAddr (Page.octets v.guest).data.toList
  size : (memLoad t.external sizeAddr 32).toNat = v.headerValue.size
  length : Resident t.external sizeAddr (le32 v.headerValue.size)
  key : Resident t.external keyAddr v.headerValue.data.toList
  bound : 1 ≤ v.headerValue.size ∧ v.headerValue.size ≤ 1024
  tail : ∀ i, v.headerValue.size ≤ i → i < 1024 →
    PhysicalMemory.read t.external (bump keyAddr i) = some 0
  pad : ∀ i, 6 ≤ i → i < 8 → PhysicalMemory.read t.external (bump dstAddr i) =
    PhysicalMemory.read s.external (bump dstAddr i)

section
omit [Bindings] translation events [MemoryModel σ]

theorem contains_array {m : σ} (h : Contains m x p.size (baByte p)) :
    Resident m x p.data.toList := by
  intro i hi
  have lt : i < p.size := by simpa only [Array.length_toList,ByteArray.size_data] using hi
  rw [h i lt,baByte,dite_eq_left lt,ByteArray.getElem_eq_getElem_data,Array.getElem_toList]

theorem macResident {m : σ} (mac : Contains m dstAddr 6 (fun i => baByte p (1056+i))) :
    Resident m dstAddr (Page.octets (Page.card p)).data.toList := by
  apply contains_array (p := Page.octets (Page.card p))
  intro i hi
  change i < 6 at hi
  rw [mac i hi]
  have opts : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end

variable [DataModel σ] [StackModel σ] [Separate σ] {file : ByteArray}
  {issue resumed : X86.State σ}

structure Checked (s resumed t : X86.State σ) (ra : Word) (file : ByteArray) : Prop where
  path : StartupPath resumed t
  frame : Frame t (if Page.validToken file then 0x1a1d else 0x1a08) 0 [ra]
  mem : t.external = resumed.external
  kept : Kept s t
  sp : stackPtr t = stackPtr s
  dst : gpr t 2 = dstAddr
  len : gpr t 0 = gpr resumed 0

theorem checkRead (q : Pending s issue ra p) (r : ReadResult issue resumed file)
    (high : srcEnd + 16 ≤ (stackPtr s).toNat) : ∃ t, Checked s resumed t ra file := by
  have before : keyAddr.toNat+1024 ≤ (stackPtr issue).toNat := by
    have := q.dist
    exact Nat.le_trans (by decide : keyAddr.toNat+1024 ≤ srcEnd) (by omega)
  have atResume : Frame resumed 0x198f 1 [gpr s 5,ra] :=
    ⟨q.frame.next r.change (by decide),q.frame.wide,r.ready,r.rip,
      q.frame.bank.next r.sp r.change before⟩
  obtain ⟨a,wa,pa,ma,sa,ka,bp⟩ := restoreFrame atResume
  have sp : stackPtr a = stackPtr s := by rw [sa,r.sp,q.sp]
  have kept : Kept s a := by
    intro j hj
    by_cases eq : j = 5
    · subst j; exact bp
    have off : ∀ k ∈ preserved, k ≠ 5 → k ∉ ([1,4,5] : List Reg) := by decide
    rw [ka j (off j hj eq),r.saved j hj,q.kept j hj eq]
  have dst := (ka 2 (by decide)).trans (r.dst.trans q.dst)
  simp only [r.count] at pa
  by_cases bound : 1 ≤ file.size ∧ file.size ≤ 1024
  · rw [ite_eq_left bound] at pa
    obtain ⟨len,src,_⟩ := r.copy bound
    have size : gpr a 0 = BitVec.ofNat 64 file.size := by
      rw [ka 0 (by decide),← len,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    obtain ⟨t,ht,kt⟩ := validateFile (beginCursor (pa.site consumePin)) (src.same ma) dst bound size
    refine ⟨t,wa.join ht.route,pa.advance ht (kt 4 (by decide)),ht.mem.trans ma,?_,
      (kt 4 (by decide)).trans sp,(kt 2 (by decide)).trans dst,
      (kt 0 (by decide)).trans (ka 0 (by decide))⟩
    intro j hj
    have safe : ∀ j ∈ preserved, j ∉ ([1,6,7,8,9,10] : List Reg) := by decide
    rw [kt j (safe j hj),kept j hj]
  · rw [ite_eq_right bound] at pa
    have no : Page.validToken file = false := by simp [Page.validToken,bound]
    exact ⟨a,wa,by rw [no]; exact pa,ma,kept,sp,dst,ka 0 (by decide)⟩

structure Committed (s t : X86.State σ) (ra : Word) (n : Nat) : Prop where
  path : StartupPath s t
  ready : ReadyToStep t
  rip : t.RIP = ra
  sp : stackPtr t = stackPtr s + 8
  kept : Kept s t
  flag : dword t 0 = 1
  change : Binary.Change s t sizeAddr.toNat (sizeAddr.toNat+4)
  size : (memLoad t.external sizeAddr 32).toNat = n
  length : Resident t.external sizeAddr (le32 n)

theorem commit {n : Nat} (h : Frame s 0x1a1d 0 [(pcAt 0x49b8)]) (limit : (pcAt 0x49b8).toNat < memoryLimit σ)
    (dst : gpr s 2 = dstAddr) (len : gpr s 0 = BitVec.ofNat 64 n)
    (bound : n ≤ 1024) (write : DataWritable s sizeAddr 4)
    (high : srcEnd ≤ (stackPtr s).toNat) : ∃ t, Committed s t (pcAt 0x49b8) n := by
  obtain ⟨a,step,pa,ga,da,size,length⟩ := writeLength h dst len bound write high
  obtain ⟨b,hb,gb⟩ := at1a20 (beginCursor (pa.site consumePin))
  have sp : stackPtr b = stackPtr a := by change gpr b 4 = _; rw [gb]; rfl
  have pb := pa.advance hb sp
  obtain ⟨t,last⟩ := ret (pb.site consumePin) pb.bank.used.1
    (by rw [pb.bank.top]; exact limit) rfl rfl
  have same := last.mem.trans hb.mem
  have edge := recordStep (pb.site consumePin)
    (ret_effect_step_data (pcAt 0x1a25)) (ret_effect_exact_data (pcAt 0x1a25))
    ⟨⟨pb.rip,pb.bank.used.1⟩,by rw [pb.bank.top]; exact limit⟩ last.step (last.rip.trans pb.bank.top)
  have before : Kept s b := by
    intro j hj
    have safe : ∀ j ∈ preserved, j ≠ 0 := by decide
    rw [gb,setReg,ite_eq_right (safe j hj),ga]
  have cell : DataWritable s (gpr s 2 + 8) 4 := by rw [dst]; exact write
  have checked := recordStep (h.site consumePin)
    (mov_m32_r32_low_effect_step_data 0x100001a1d 0 (.base 2 (.d8 8)) (by decide) (by decide) (by decide))
    (mov_m32_r32_low_effect_exact_data 0x100001a1d 0 (.base 2 (.d8 8)) (by decide) (by decide) (by decide))
    ⟨h.rip,cell⟩ step pa.rip
  exact ⟨t,.cons (by rw [Member,h.rip]; decide) checked (.above da (by decide))
    (hb.route.join (.cons (by rw [Member,pb.rip]; decide) edge (.still last.mem) (.nil _))),
    last.ready,last.rip.trans pb.bank.top,by rw [last.rsp,sp,show stackPtr a = stackPtr s from congrFun ga 4],
    thenKept before (singleKept last.keep),by rw [dword,last.keep 0 (by decide),gb]; rfl,
    da.then (.still same),by rw [same]; exact size,by rw [same]; exact length⟩

end JobChannel.HTTPS.Agent.ServiceElf.Launch.Machine
