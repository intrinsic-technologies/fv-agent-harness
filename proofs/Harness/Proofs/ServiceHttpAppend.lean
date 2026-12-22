import Harness.Proofs.ServiceHttpBuffer
import Harness.Proofs.ServiceHttpLength

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Buffer (Space Appended)
open ToolsArgs (CStringAt)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u v : X86.State σ} {pre xs ys : Bytes}
    {i j k m n spill lo hi : Nat} {ra base d : Word}

structure HeaderAt (s : X86.State σ) (i : Nat) (pre : Bytes) : Prop where
  frame : Saved s i 8 []
  high : 0x1013e8520 + 64 ≤ (stackPtr s).toNat
  aligned : stackPtr s = stackBuf s
  data : RequestAt s (stackPtr s) (descriptor s) pre

def HeaderChange (s t : X86.State σ) :=
  Binary.Change s t ((stackPtr s).toNat - 64) ((descriptor s).toNat + 16)

structure HeaderStep (s t : X86.State σ) (i : Nat) (xs : Bytes) : Prop where
  walk : Walk s t
  atEnd : HeaderAt t i xs
  sp : stackPtr t = stackPtr s
  fixed : ∀ r ∈ ([3,5,14,15] : List Reg), gpr t r = gpr s r
  change : HeaderChange s t

theorem HeaderStep.desc (h : HeaderStep s t i xs) : descriptor t = descriptor s := by
  rw [descriptor,descriptor,h.fixed 5 (by decide)]

theorem HeaderStep.join (h : HeaderStep s t i xs) (q : HeaderStep t u j ys) :
    HeaderStep s u j ys := by
  have ch := q.change
  rw [HeaderChange,h.sp,h.desc] at ch
  exact ⟨h.walk.join q.walk,q.atEnd,q.sp.trans h.sp,
    fun r hr => (q.fixed r hr).trans (h.fixed r hr),h.change.then ch⟩

structure Entered (s u : X86.State σ) (j k : Nat) (pre xs : Bytes) : Prop where
  walk : Walk s u
  frame : Saved u j 7 [pcAt k]
  delta : Binary.Change s u ((stackPtr s).toNat-8) (stackPtr s).toNat
  distance : (stackPtr u).toNat + 8 = (stackPtr s).toNat
  sp : stackPtr u + 8 = stackPtr s
  current : RequestAt u (stackPtr s) (descriptor s) pre
  space : Space u (descriptor s) (stackPtr s) (used pre) 1408 xs

theorem HeaderAt.enter [Separate σ] (p : HeaderAt s i pre) (c : Called s t u m j k)
    (ptr : gpr u 7 = descriptor s)
    (fits : (pre ++ xs).length < 1408) (pos : 0 < xs.length) :
    Entered s u j k pre xs := by
  have b := p.frame.bank
  have ch := Binary.store c.store (Nat.le_trans b.room.low MemoryLayout.limit_le)
  have dist : (stackPtr u).toNat+8 = (stackPtr s).toNat := by rw [c.sp]; exact pushNat b
  have delta : Binary.Change s u ((stackPtr s).toNat-8) (stackPtr s).toNat :=
    ch.expand (by rw [← c.sp]; omega) (by rw [← c.sp]; exact Nat.le_of_eq dist)
  have current := p.data.above delta (Nat.le_refl _)
  exact ⟨c.walk,c.frame b,delta,dist,by rw [c.sp,pushAddr,BitVec.sub_add_cancel],current,
    current.space ptr (Nat.le_of_eq dist) fits pos⟩

omit [DataModel σ] in
theorem Called.regs {changed : List Reg} (c : Called s t u m j k) (keep : Keep s t changed)
    (ok : ∀ r ∈ ([3,5,14,15] : List Reg), r ∉ changed := by decide) :
    ∀ r ∈ ([3,5,14,15] : List Reg), gpr u r = gpr s r := by
  intro r hr
  have nz := (show ∀ r ∈ ([3,5,14,15] : List Reg), r ∉ ([4] : List Reg) by decide) r hr
  exact (c.push.keep r nz).trans (keep r (ok r hr))

theorem Entered.leave [Separate σ] (e : Entered s u j k pre xs) (p : HeaderAt s i pre)
    (f : ∀ r ∈ ([3,5,14,15] : List Reg), gpr u r = gpr s r)
    (app : Appended u v (pcAt k) (descriptor s) (stackPtr s) (used pre) xs spill)
    (depth : spill ≤ 56 := by decide) :
    HeaderStep s v k (pre ++ xs) := by
  obtain ⟨ch,current⟩ := e.current.append e.space app
  have dist := e.distance
  have span := p.data.extent
  have large := p.high
  have change : Binary.Change s v ((stackPtr s).toNat-64) ((descriptor s).toNat+16) :=
    (e.delta.expand (by omega) (by omega)).then (ch.expand (by omega) (Nat.le_refl _))
  have sp : stackPtr v = stackPtr s := app.rsp.trans e.sp
  have fixed : ∀ r ∈ ([3,5,14,15] : List Reg), gpr v r = gpr s r := by
    intro r hr
    have ok := (show ∀ r ∈ ([3,5,14,15] : List Reg), r ∈ preserved by decide) r hr
    exact (app.saved _ ok).trans (f r hr)
  have desc : descriptor v = descriptor s := by rw [descriptor,descriptor,fixed 5 (by decide)]
  refine ⟨e.walk.join app.walk,⟨⟨p.frame.next change (by
    unfold Launch.Machine.textEnd; omega),p.frame.wide,app.ready,app.rip,
    by rw [sp]; exact p.frame.bank.free.move change,trivial⟩,by rw [sp]; exact large,?_,?_⟩,
    sp,fixed,change⟩
  · rw [sp,p.aligned,stackBuf,stackBuf,fixed 5 (by decide)]
  · rw [sp,desc]; exact current

theorem Entered.str (e : Entered s u j k pre xs)
    (high : 0x1013e8520 + 64 ≤ (stackPtr s).toNat)
    (src : CStringAt s d xs) (low : d.toNat + xs.length + 1 ≤ 0x1013e8520)
    (ptr : gpr u 6 = d) :
    CStringAt u (gpr u 6) xs ∧ (gpr u 6).toNat + xs.length + 9 ≤ (stackPtr u).toNat := by
  have small := (stackPtr s).isLt
  have dist := e.distance
  rw [ptr]
  exact ⟨⟨src.src.move e.delta (by rw [List.length_append,List.length_singleton]; omega)
    (by omega),src.clean⟩,by omega⟩

variable [StackModel σ] [Separate σ]

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
