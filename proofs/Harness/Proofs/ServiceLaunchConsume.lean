import Harness.Proofs.ServiceLaunchReady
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

variable {x : Word} {p file : ByteArray} {issue resumed : X86.State σ}
variable [DataModel σ] [StackModel σ] [Separate σ]

structure Consumed (s t : X86.State σ) (p file : ByteArray) : Prop where
  ready : ReadyToStep t
  rip : t.RIP = stackTop s
  sp : stackPtr t = stackPtr s + 8
  kept : Kept s t
  delta : Delta s t (stackPtr s).toNat
  answer : dword t 0 = flag32 (Page.parse p file).isSome
  clear : Contains t.external srcAddr 4096 (fun _ => 0)
  page : Resident t.external srcAddr (Page.consume p file).2.data.toList
  valid : ∀ v, (Page.consume p file).1 = some v → AccessReady s t v
  invalid : (Page.consume p file).1 = none → Contains t.external dstAddr 1036 (fun _ => 0)

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] [StackModel σ] [Separate σ] in
theorem scrubbed (zero : Contains t.external srcAddr 4096 (fun _ => 0)) :
    Resident t.external srcAddr (Page.consume p file).2.data.toList := by
  apply contains_array (p := (Page.consume p file).2)
  intro i hi
  change i < (Page.zeros 4096).size at hi
  rw [Page.size_zeros] at hi
  change PhysicalMemory.read t.external _ = some (baByte (Page.zeros 4096) i)
  rw [zero_byte]; exact zero i hi

theorem denied {n : Nat} (h : Frame s 0x18e5 2 [(pcAt 0x49b8)]) (limit : (pcAt 0x49b8).toNat < memoryLimit σ)
    (atReject : Frame t 0x1a08 n [(pcAt 0x49b8)]) (dst : gpr t 2 = dstAddr)
    (input : Inputs s p) (high : srcEnd ≤ (stackPtr s).toNat)
    (sp : stackPtr t = stackPtr s) (kept : Kept s t) (delta : Delta s t (stackPtr s).toNat)
    (clear : Contains t.external srcAddr 4096 (fun _ => 0)) (no : Page.parse p file = none) :
    ∃ u, Consumed s u p file ∧ StartupPath t u := by
  obtain ⟨u,out⟩ := reject atReject limit dst (input.dest.move delta.change) (by rw [sp]; exact high)
  have zero := clear.next out.change (.inr (by decide)) (by decide)
  refine ⟨u,⟨out.ready,out.rip.trans h.bank.top.symm,by rw [out.sp,sp],thenKept kept out.kept,
    delta.join (.dest out.change (by decide) (by decide) high),by rw [no]; exact out.flag,
    zero,scrubbed (t := u) zero,?_,fun _ => out.empty⟩,out.path⟩
  intro v ok
  change Page.parse p file = some v at ok
  rw [no] at ok
  contradiction

theorem prepare (h : Frame s 0x18e5 2 [(pcAt 0x49b8)]) (limit : (pcAt 0x49b8).toNat < memoryLimit σ)
    (args : gpr s 6 = srcAddr ∧ gpr s 7 = dstAddr) (input : Inputs s p)
    (high : srcEnd + 16 ≤ (stackPtr s).toNat) (file : ByteArray) :
    ∃ t, if Page.network p then Pending s t (pcAt 0x49b8) p
      else Consumed s t p file ∧ StartupPath s t := by
  have above : srcEnd ≤ (stackPtr s).toNat := by omega
  obtain ⟨a,v⟩ := validate h args input above
  cases yes : Page.network p with
  | true => exact request v yes input high
  | false =>
    have pos := v.frame
    rw [yes] at pos
    obtain ⟨t,result,path⟩ := denied (file := file) h limit pos v.dst input above v.sp v.kept
      v.delta v.clear (by simp [Page.parse,yes])
    exact ⟨t,result,v.path.join path⟩

theorem resume (h : Frame s 0x18e5 2 [(pcAt 0x49b8)]) (limit : (pcAt 0x49b8).toNat < memoryLimit σ)
    (input : Inputs s p) (high : srcEnd + 16 ≤ (stackPtr s).toNat)
    (online : Page.network p = true) (q : Pending s issue (pcAt 0x49b8) p)
    (r : ReadResult issue resumed file) :
    ∃ t, Consumed s t p file ∧ StartupPath resumed t := by
  have above : srcEnd ≤ (stackPtr s).toNat := by omega
  obtain ⟨a,check⟩ := checkRead q r high
  have delta := (q.delta.join (Delta.dest r.change (by decide) (by decide) above)).join
    (.same check.mem)
  have clear : Contains a.external srcAddr 4096 (fun _ => 0) := by
    rw [check.mem]; exact q.clear.next r.change (.inr (by decide)) (by decide)
  have pos := check.frame
  cases yes : Page.validToken file with
  | false =>
    rw [yes] at pos
    obtain ⟨t,result,path⟩ := denied (file := file) h limit pos check.dst input above
      check.sp check.kept delta clear (by simp [Page.parse,yes])
    exact ⟨t,result,check.path.join path⟩
  | true =>
    rw [yes] at pos
    have bound : 1 ≤ file.size ∧ file.size ≤ 1024 := by
      have valid := yes
      rw [Page.validToken,Bool.and_eq_true] at valid
      exact of_decide_eq_true valid.1
    obtain ⟨n,src,changed⟩ := r.copy bound
    have len : gpr a 0 = BitVec.ofNat 64 file.size := by
      rw [check.len,← n,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    obtain ⟨t,out⟩ := commit pos limit check.dst len bound.2 (delta.change.write input.len)
      (by rw [check.sp]; exact above)
    have zero := clear.next out.change (.inr (by decide)) (by decide)
    have ok : Page.parse p file = some (Page.fields file (Page.card p)) := by
      rw [Page.parse,online,yes]; rfl
    refine ⟨t,⟨out.ready,out.rip.trans h.bank.top.symm,by rw [out.sp,check.sp],
      thenKept check.kept out.kept,delta.join (.dest out.change (by decide) (by decide) above),
      by rw [ok]; exact out.flag,zero,scrubbed (t := t) zero,?_,?_⟩,check.path.join out.path⟩
    · intro v valid
      change Page.parse p file = some v at valid
      rw [ok,Option.some.injEq] at valid
      subst v
      refine ⟨?_,out.size,out.length,?_,bound,?_,?_⟩
      · have mac := q.mac.next r.change (.inl (by decide)) (by decide)
        have here : Contains a.external dstAddr 6 (fun i => baByte p (1056+i)) := by
          rw [check.mem]; exact mac
        exact macResident (here.next out.change (.inl (by decide)) (by decide))
      · have key := (src.same check.mem).value
        have fit : keyAddr.toNat + file.size ≤ 2^64 :=
          Nat.le_trans (Nat.add_le_add_left bound.2 _) (by decide)
        exact contains_array (p := file) (key.next out.change (.inr (by decide)) fit)
      · intro i lo hi
        change file.size ≤ i at lo
        have addr := q.space.address hi
        rw [out.change.other _ (.inr (Nat.le_trans (by decide : sizeAddr.toNat + 4 ≤ keyAddr.toNat)
          (by rw [addr]; omega))),check.mem,changed.other _ (.inr (by rw [addr]; omega))]
        exact q.empty i hi
      · intro i lo hi
        have addr := input.dest.address (i := i) (by omega)
        have low : (bump dstAddr i).toNat < sizeAddr.toNat := by
          rw [addr]; exact Nat.add_lt_add_left hi _
        rw [out.change.other _ (.inl low),check.mem,
          r.change.other _ (.inl (Nat.lt_of_lt_of_le low (by decide))),q.pad _ lo hi]
    · intro bad
      change Page.parse p file = none at bad
      rw [ok] at bad
      contradiction

/-- A bad network page returns without issuing a syscall. Otherwise execution
stops on the measured syscall instruction. The continuation is universal over
concrete kernel returns and requires their actual memory and register effects. -/
theorem consume_page (h : Frame s 0x18e5 2 [(pcAt 0x49b8)]) (limit : (pcAt 0x49b8).toNat < memoryLimit σ)
    (args : gpr s 6 = srcAddr ∧ gpr s 7 = dstAddr) (input : Inputs s p)
    (high : srcEnd + 16 ≤ (stackPtr s).toNat) (file : ByteArray) :
    ∃ a, if Page.network p then Pending s a (pcAt 0x49b8) p ∧
      ∀ b, ReadResult a b file → ∃ t, Consumed s t p file ∧ StartupPath b t
    else Consumed s a p file ∧ StartupPath s a := by
  obtain ⟨a,out⟩ := prepare h limit args input high file
  refine ⟨a,?_⟩
  cases yes : Page.network p with
  | false => rw [yes] at out; exact out
  | true =>
    rw [yes] at out
    exact ⟨out,fun _ r => resume h limit input high yes out r⟩

end JobChannel.HTTPS.Agent.ServiceElf.Launch.Machine
