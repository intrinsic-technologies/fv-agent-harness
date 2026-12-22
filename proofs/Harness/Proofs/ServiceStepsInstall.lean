import Harness.Proofs.ServiceStepsLoads
import Harness.Proofs.ServiceStepsPhysical
import Harness.Proofs.ServiceHttpRoom

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Slot
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Harness.Spec.Runtime Kernel.Spec.Layout Kernel.Spec.Platform Harness.Proofs.KernelSupport.LifterPaging
open Secure
open Pipes (Tape)
variable {s t a b : CPU} {r : KernelRun} {k i j n l u v : Nat}
    {log : Tape} {env : Environment Mem} {p : Code.Port}
    {e : Secure.Event Mem} {es : List (Secure.Event Mem)}
variable {x y : Word}

theorem Backed.source (h : Backed s.external.ram) (ok : Area x n) :
    ∃ data, ByteSource s x data ∧ data.length = n := by
  let b : Fin n → UInt8 := fun i => memByte s.external (bump x i.val)
  refine ⟨List.ofFn b,⟨?_,?_⟩,List.length_ofFn⟩
  · intro i lt
    rw [List.length_ofFn] at lt
    exact (h.perms (ok.part (by omega))).1
  · intro i lt
    rw [List.getElem_ofFn]
    have valid := (h.ok ok.span).2 i (by rw [List.length_ofFn] at lt; exact lt)
    change (PhysicalMemory.read s.external (bump x i)).isSome at valid
    change PhysicalMemory.read s.external (bump x i) = some (memByte s.external (bump x i))
    unfold memByte
    cases eq : PhysicalMemory.read s.external (bump x i) <;> simp [eq] at valid ⊢

theorem Backed.access (h : Backed s.external.ram) : Access s := by
  constructor <;> first
    | exact (h.perms (by unfold Area; decide)).1
    | exact (h.perms (by unfold Area; decide)).2

theorem Loads.table (h : Loads s.external.ram) (live : Backed s.external.ram)
    (low : 0x10002e000 ≤ x.toNat) (high : x.toNat + 8 ≤ 0x10002f280)
    (pin : WordPin x y) : TableWord s x y :=
  ⟨(live.perms (.inl (by omega))).1,h.word low high pin⟩

theorem Installed.startAccess (h : Installed r k s) (loads : Loads s.external.ram) :
    StartAccess s := by
  have size : root4.length = 525 := Harness.Spec.Deployment.anchorLength
  refine ⟨loads.policy h.live,?_,?_,?_,?_,?_,?_,h.live.source (by unfold Area; decide),
    (h.live.perms (by unfold Area; decide)).2,(h.live.perms (by unfold Area; decide)).2,
    (h.live.perms (by unfold Area; decide)).2,(h.live.perms (by unfold Area; decide)).1⟩
  all_goals try rw [size]
  all_goals exact loads.table h.live (by decide) (by decide) (by decide +kernel)

structure Cold (s : CPU) : Prop where
  started : memLoad s.external startedAddr 8 = 0
  verified : memLoad s.external verifiedAddr 8 = 0
  connected : memLoad s.external connectedAddr 8 = 0
  deadline : memLoad s.external deadlineAddr 64 = 0
  finishBy : memLoad s.external finishByAddr 64 = 0
  arena : ZeroArena s.external

theorem Loads.cold (h : Loads s.external.ram) : Cold s := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact h.blank (by decide) (by decide) (by decide)
  · exact h.blank (by decide) (by decide) (by decide)
  · exact h.blank (by decide) (by decide) (by decide)
  · exact h.blank (by decide) (by decide) (by decide)
  · exact h.blank (by decide) (by decide) (by decide)
  intro i hi
  have eq := History.Machine.addr arenaAddr i (by
    change 0x100060130 + i < 2^64; change i < 0x100000 at hi; omega)
  change (bump arenaAddr i).toNat = 0x100060130 + i at eq
  change i < 0x100000 at hi
  exact (atPhys _ (x := bump arenaAddr i) (.inl (by omega))).trans
    (h.zero _ (by omega) (by omega))

end JobChannel.HTTPS.Agent.ServiceElf.Slot
