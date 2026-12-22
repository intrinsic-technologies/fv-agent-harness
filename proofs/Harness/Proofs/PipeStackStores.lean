import Harness.Proofs.PipeMemoryFrames
import X86Proofs.Instructions.Call.Triple
import X86Proofs.Instructions.Push.Triple
import X86Proofs.Instructions.Pop.Triple

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}

open Pipes
variable {u l : Nat} {w : Word} {mem mem' : Ram}

theorem stack [Bindings] (root : Word) :
    @StackModel Uart.Bus _ _ _ _ (fetch root) (data root) :=
  letI := fetch root
  letI := data root
  { modelReady_stack := fun h => h.stack
    dataReady_cet := fun h => h.cr4.toControlFlowEnforcementDisabled
    translateStack := fun h lin n size pos _ shadow _ cpl _ live =>
      h.translateAccess lin .Memory_Write n size pos shadow (cpl.trans h.rpl) live.lo live.hi }

structure Cell (m : Ram) (a : Word) : Prop where
  lo : 0x1200000 ≤ a.toNat
  hi : a.toNat + 8 ≤ 0x1600000
  live : ∀ j < 8, (m[a + BitVec.ofNat 64 j]?).isSome

theorem Cell.writable (h : Cell mem a) : Writable mem a 8 := by
  have lo := h.lo
  have hi := h.hi
  refine ⟨⟨by omega,Nat.le_trans hi (by decide),h.live⟩,?_⟩
  intro j lt hit
  have bd : 0x1600000 ≤ c6iMetalLayout.pageTables.base.toNat := by decide
  have low := Nat.le_trans bd hit.1
  rw [small_add (by omega)] at low
  omega

theorem Cell.transport (h : Cell mem a) (eq : Below mem' mem) : Cell mem' a := by
  have hi := h.hi
  refine ⟨h.lo,hi,?_⟩
  intro j lt
  rw [eq _ (by rw [small_add (by omega)]; omega)]
  exact h.live j lt

theorem Cell.stage (h : Cell (r.state k).cpu.external a) :
    Cell (Low.stage r k).external.ram a := by rwa [stage_ram]

theorem Cell.load (h : Cell mem a) (eq : Below mem' mem) :
    memLoad mem' a 64 = memLoad mem a 64 := by
  have hi := h.hi
  have each : ∀ i ∈ List.range (64/8), memByte mem' (a + BitVec.ofNat 64 i) =
      memByte mem (a + BitVec.ofNat 64 i) := by
    intro j hj
    have := List.mem_range.mp hj
    change (mem'[_]?).getD 0 = (mem[_]?).getD 0
    rw [eq _ (by rw [small_add (by omega)]; omega)]
  unfold memLoad
  generalize (0 : BitVec 64) = init
  revert each
  induction List.range (64/8) generalizing init with
  | nil => intro; rfl
  | cons i is ih =>
    intro all
    rw [List.foldl_cons,List.foldl_cons,all i List.mem_cons_self]
    exact ih _ fun j mem => all _ (List.mem_cons_of_mem _ mem)

theorem Cell.store (h : Cell mem a) (x : Word) (v : BitVec n) : Cell (memStore mem x v) a :=
  ⟨h.lo,h.hi,fun j lt => memStore_isSome mem x v _ (h.live j lt)⟩

structure Pushed (r : KernelRun) (k : Nat) (root q a v : Word) : Prop where
  dest : Reached r (k+1) root q
  entry : Cell (r.state k).cpu.external a
  ptr : reg (stage r (k+1)) 4 = a
  regs : ∀ j, j ≠ 4 → reg (stage r (k+1)) j = reg (stage r k) j
  store : After r k a v
  quiet : NoIssue r k
  high : Held r k (k+1)

theorem Pushed.over (h : Pushed r k root q a w) : Over r k (k+1) := by
  refine Over.single ?_ h.quiet
  intro y low
  rw [h.store y (by omega)]
  refine memStore_getElem?_of_ne _ _ _ _ ?_
  intro j lt eq
  have lo := h.entry.lo
  have hi := h.entry.hi
  have addr := small_add (a := a) (i := j) (by omega)
  rw [eq] at addr
  omega

theorem Pushed.top (h : Pushed r k root q a w) :
    memLoad (r.state (k+1)).cpu.external a 64 = w := by
  rw [(h.entry.store a w).load h.store,memLoad_memStore _ _ (by decide) (by decide)]

theorem Pushed.keep (h : Pushed r k root q a w) (c : Cell (r.state k).cpu.external x) :
    Cell (r.state (k+1)).cpu.external x := (c.store _ _).transport h.store

theorem pushStep (o : Ordinary r) (h : Reached r k root p)
    (sp : reg (stage r k) 4 - 8 = a) (room : Cell (r.state k).cpu.external a)
    (part : Slice p bs) (target value : Cpu → Word)
    (step : letI := binding r k
            letI := fetch root
            letI := data root
            StepEffect (DataPushPre p) (codeRange p bs) (pushEffect target value))
    (exactStep : letI := binding r k
                 letI := fetch root
                 letI := data root
                 StepExact (DataPushPre p) (codeRange p bs) (pushEffect target value)) :
    Pushed r k root (target (stage r k)) a (value (stage r k)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  letI := stack root
  have addr : pushAddr (stage r k) = a := sp
  have wr := room.stage.writable
  rw [←addr] at wr
  have pre : DataPushPre p (stage r k) := ⟨h.pc,wr.valid root⟩
  have fetches := part.fetch (s := stage r k) h.code
  obtain ⟨t,st,ready,e⟩ := step _ h.ready.toReady fetches pre
  have mem := exactStep _ h.ready.toReady fetches pre t st
  rw [pushEffect_applyWrites_external] at mem
  have eff : EffectAt r k root t (target (stage r k)) a (value (stage r k)) := by
    rw [←addr]
    refine ⟨st,Ready.active (root := root) ready,e.rip,mem,?_,?_,e.agrees.rest⟩
    · rw [mem,store_ram]
    · rw [mem,store_quiet _ _ _ (fun _ lt => wr.low lt)]
  have result : quietResult r k t := eff.processor o.booted
  refine ⟨result.atNext o eff.ready eff.pc h.covered,room,?_,?_,afterStore o.booted h.covered eff,
    eff.noIssue o.booted room.hi,eff.held o h.covered room.hi⟩
  · rw [result.next o]
    exact Eq.trans (show reg t 4 = pushAddr (stage r k) from e.writes.1) addr
  · intro j ne
    rw [result.next o]
    exact e.agrees.agree (.reg j) (by simp; exact ne) rfl

theorem call (o : Ordinary r) (h : Reached r k root p)
    (sp : reg (stage r k) 4 - 8 = a) (room : Cell (r.state k).cpu.external a)
    (d : BitVec 32) (part : Slice p (encodeCallRel32 d))
    (low : (branchTarget p 5 (d.signExtend 64)).toNat < 2^32) :
    Pushed r k root (branchTarget p 5 (d.signExtend 64)) a (p+5) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  letI := stack root
  exact pushStep o h sp room part _ _ (call_rel32_effect_step_data p d low)
    (call_rel32_effect_exact_data p d low)

end JobChannel.HTTPS.Agent.Low
