import Harness.Proofs.KernelSupport.LiftedRing0.Code
import Harness.Proofs.KernelSupport.LiftedRing0.ring0_checked_add
import X86Proofs.Program.Entry
import X86Proofs.Lift.Literal
import X86Proofs.Instructions.Add.Operation

namespace Harness.Proofs.KernelSupport

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs

namespace PagingFixture

def seed : RamState :=
  Profile.initialState .user (fun _ => false) Ram.empty (Vector.replicate 16 0) 0 default 0 0

def query : Cpuid.Query := fun _ _ leaf _ => .ok <| match leaf with
  | 0 => (7,0,0,0)
  | 1 => (0,0,0,0x19000)
  | 0x80000000 => (0x80000008,0,0,0)
  | 0x80000008 => (0x3034,0,0,0)
  | _ => (0,0,0,0)

@[instance_reducible] def processor : Processor :=
  ((Processor.initialize query seed .Core 64).toOption.get (by decide +kernel))

@[instance_reducible] def platform : Bindings where
  processor := processor
  numerical := by
    intro σ
    constructor <;> constructor <;> intros <;> exact throw (.externalFailure "unused numerical operation")
  remainderReduction := .fixed 0
  fxsave := by
    intro σ
    constructor <;> constructor <;> intros <;> exact throw (.externalFailure "unused FXSAVE operation")
  compareMemory := .fixed false false false
  stackReturn := .fixed false false
  memoryType := { MemoryType.Config.default with mtrrCap := 0 }
  cacheControl := .unavailable
  msrReadAllowedFallback := inferInstance
  msrWriteAllowedFallback := inferInstance
  msrReadFallback := inferInstance
  msrWriteBehaviorFallback := inferInstance
  msrCommitFallback := inferInstance
  portRead := inferInstance
  portWrite := inferInstance
  invalidateAllTranslations := inferInstance
  invalidateTranslations := inferInstance
  cacheInvalidate := inferInstance
  cacheFlush := inferInstance
  cacheWriteback := inferInstance
  prefetch := Bindings.Cache.ignorePrefetch
  stringStride := inferInstance
  timestamp := inferInstance
  daz16 := ⟨fun _ => throw (.externalFailure "unused DAZ16")⟩
  ftz16 := ⟨fun _ => throw (.externalFailure "unused FTZ16")⟩

def wordImage (a v : Nat) : CodeMap := (List.range 8).map fun i =>
  (BitVec.ofNat 64 (a+i), UInt8.ofNat (v >>> (8*i)))

structure KernelRam where
  bytes : CodeMap

instance : PhysicalMemory KernelRam where
  read ram pa := ram.bytes.lookup pa
  write ram pa value := ⟨(pa,value) :: ram.bytes⟩

set_option maxRecDepth 16384

private def shiftedBytes : _root_.Prelude.Bytes.Chunked := include_chunked_bytes "shift64.bin"

def functionBytes (pc : BitVec 64) : List UInt8 :=
  if pc = 0x200040 then shiftedBytes.toList else LiftedRing0.load0Section.bytes.toList.take 20

theorem images_match_lift :
    functionBytes 0x200000 = LiftedRing0.Fn.ring0_checked_add.code.bytes ∧
    functionBytes 0x200040 = LiftedRing0.Fn.ring0_checked_add.code.bytes := by
  constructor <;> kernel_rfl

def ringRam (pc : BitVec 64) : KernelRam := ⟨
  codeRange pc (functionBytes pc) ++
  ([(0xc000,0xd023),(0xd000,0xe023),(0xe008,0xf023),(0xe000,0x10023),
    (0xf000,0x200063),(0x10048,0x9063),(0x9000,0),(0x9008,0x270000)] : List (Nat × Nat)).flatMap
    (fun (a,v) => wordImage a v)⟩

def ringState (pc a b : BitVec 64) : State KernelRam :=
  Profile.initialState (.kernel ⟨0,0⟩) (fun _ => false) (ringRam pc)
    ((((Vector.replicate 16 0).set! 4 0x9008).set! 7 a).set! 6 b) pc default 0xc000 0

def ringSteps (s : State KernelRam) : Nat → Option (State KernelRam)
  | 0 => some s
  | n+1 =>
    letI := platform
    match Machine.step s with
    | some (.next t) => ringSteps t n
    | _ => none

def returned (pc a b : BitVec 64) :=
  (ringSteps (ringState pc a b) 7).map (fun s => (s.RIP,s.CPL,s.GPR[0]))

private def unroll {ε σ β : Type} (body : Unit → β → Runtime.PartialSpecM ε σ (ForInStep β)) :
    Nat → β → Runtime.PartialSpecM ε σ β
  | 0, x => Runtime.PartialLoop.forIn x body
  | n+1, x => do
    match ← body () x with
    | .done y => pure y
    | .yield y => unroll body n y

private theorem forIn_unroll {ε σ β : Type} (x : β)
    (body : Unit → β → Runtime.PartialSpecM ε σ (ForInStep β)) (n : Nat) :
    forIn Runtime.PartialLoop.mk x body = unroll body n x := by
  change Runtime.PartialLoop.forIn x body = _
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    conv => lhs; rw [Runtime.PartialLoop.forIn]
    simp only [unroll, ← ih]
    congr 1

private def computeStep (s : State KernelRam) :
    letI := platform
    { r : Option (StepResult KernelRam) // Machine.step s = r } :=
  ⟨_, by
    simp only [Machine.step, Step]
    rfl⟩

private def computeSteps (s : State KernelRam) : Nat → Option (State KernelRam)
  | 0 => some s
  | n+1 => match (computeStep s).val with
    | some (.next t) => computeSteps t n
    | _ => none

private theorem ringSteps_eq (s : State KernelRam) (n : Nat) :
    ringSteps s n = computeSteps s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [ringSteps, computeSteps, (computeStep s).property]
    split <;> simp_all

def postAdd (pc sum b flags : BitVec 64) : State KernelRam :=
  let start := ringState pc 0 0
  let base := (ringSteps start 3).getD start
  { base with GPR := (base.GPR.set! 6 b).set! 7 sum, RFLAGS := flags }

def slice64 (x : BitVec 64) : BitVec 64 := Runtime.BitSlice.get x 0 64

def rawAdd (a b : BitVec 64) := (Instructions.Operations.ADD 64 (slice64 a) (slice64 b)).run
  (ringState 0 0 0)

def rawSum (a b : BitVec 64) : BitVec 64 :=
  Runtime.assignSlice a 0 64 ((rawAdd a b).1.toOption.getD 0)

private theorem rawAdd_eq (a b : BitVec 64) :
    rawAdd a b = (.ok (a+b), setFlags (ringState 0 0 0) (addSpec a b).2) := by
  have full (x : BitVec 64) : slice64 x = x := bitSlice_get_bits_self (w := 64) x
  simp only [rawAdd, full]
  exact add_operation (ringState 0 0 0) 64 (by decide) a b

private theorem rawSum_eq (a b : BitVec 64) : rawSum a b = a+b := by
  simp [rawSum, rawAdd_eq, x86_runtime, Except.toOption]

private def moved (x : BitVec 64) : BitVec 64 :=
  Runtime.assignSlice (0xffffffffffffffff : BitVec 64) 0 64 (slice64 x)

private theorem moved_eq (x : BitVec 64) : moved x = x := by
  simp [moved, slice64, x86_runtime]

private def observe (s : State KernelRam) := (s.RIP,s.CPL,s.GPR[0])

private theorem ringSteps_append (s : State KernelRam) (m n : Nat) :
    ringSteps s (m+n) = (ringSteps s m).bind (fun t => ringSteps t n) := by
  induction m generalizing s with
  | zero => simp [ringSteps]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [ringSteps]
    split <;> simp_all

private theorem carry_lt (a b : BitVec 64) : (addSpec a b).2.CF = decide (a+b < a) := by
  change decide ((a+b).toNat ≠ a.toNat+b.toNat) = decide ((a+b).toNat < a.toNat)
  rw [BitVec.toNat_add]
  have ha := a.isLt
  have hb := b.isLt
  change a.toNat < 18446744073709551616 at ha
  change b.toNat < 18446744073709551616 at hb
  apply decide_eq_decide.mpr
  change (a.toNat+b.toNat) % 18446744073709551616 ≠ a.toNat+b.toNat ↔
    (a.toNat+b.toNat) % 18446744073709551616 < a.toNat
  omega

def CheckedAddAt (pc : BitVec 64) : Prop := ∀ a b : BitVec 64,
  returned pc a b = some (0x270000,0,if a+b < a then 0xffffffffffffffff else a+b)

private theorem composeCheckedAdd (pc : BitVec 64)
    (first : ∀ a b, ringSteps (ringState pc a b) 3 =
      some (postAdd pc (rawSum a b) b (rawAdd a b).2.RFLAGS))
    (last : ∀ sum b (flags : StatusFlags),
      (ringSteps (postAdd pc sum b (flags.store 2)) 4).map observe =
        some (0x270000,0,if flags.CF then 0xffffffffffffffff else moved sum)) :
    CheckedAddAt pc := by
  intro a b
  change (ringSteps (ringState pc a b) (3+4)).map observe = _
  rw [ringSteps_append, first, rawSum_eq, rawAdd_eq]
  change (ringSteps (postAdd pc (a+b) b ((addSpec a b).2.store 2)) 4).map observe = _
  rw [last, moved_eq, carry_lt]
  simp

macro "check_ring0_placement" : tactic => `(tactic| (
  apply composeCheckedAdd
  · intro a b
    simp only [postAdd, ringSteps_eq]
    kernel_rfl
  · intro sum b flags
    simp only [postAdd, ringSteps_eq]
    rcases flags with ⟨cf,pf,af,zf,sf,ofl⟩
    cases cf <;> cases pf <;> cases af <;> cases zf <;> cases sf <;> cases ofl <;> (as_aux_lemma => kernel_rfl)))

end PagingFixture
end Harness.Proofs.KernelSupport
