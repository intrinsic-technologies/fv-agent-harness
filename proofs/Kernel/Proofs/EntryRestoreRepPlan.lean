import Kernel.Proofs.EntryRestoreRepWitness
import Kernel.Proofs.NicExecGuard
import Kernel.Proofs.MacLogState

namespace Kernel.Proofs.Direct.EntryRestore.Rep.Wipe
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.PageTable
open Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Statement
open Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {j : Wipe} {i k start stop : Nat} {w : InitialWorld} {e : PlatformEnv}
  {a b c : PlatformState} {o : StepObs} {sig : SignalSchedule}

theorem Cursor.text (h : Cursor j i a) : inText a.cpu.RIP := (pinned .q _ h.site).1

variable [Kernel.Proofs.NetworkConfig]

theorem Exit.workspace (h : Exit w e j b c) : Frame Workspace b.cpu.external c.cpu.external := by
  refine h.keep.mono fun p hp => ⟨?_,Inputs.stable h.ready.cpu.world (.inl hp)⟩
  intro hit
  have := bounds hit
  unfold Workspace at hp
  omega

theorem Exit.flag (h : Exit w e j b c) :
    ramReadU32 c.cpu.external MacLog.flag = ramReadU32 b.cpu.external MacLog.flag :=
  MacLog.flag_frame fun u => h.workspace _ (.inl (MacLog.flag_bss u))

theorem Exit.keepOther {j' : Wipe} (h : Exit w e j b c) (other : j ≠ j') :
    Frame j'.area b.cpu.external c.cpu.external := by
  refine h.keep.mono fun p hp => ⟨?_,stable hp h.ready.cpu.world⟩
  intro hit
  cases j <;> cases j'
  · exact other rfl
  · change 0x800000 ≤ _ ∧ _ < 0x804000 at hp
    change 0xbc3ef0000 ≤ _ ∧ _ < 0xbc3ef1000 at hit
    omega
  · change 0x800000 ≤ _ ∧ _ < 0x804000 at hit
    change 0xbc3ef0000 ≤ _ ∧ _ < 0xbc3ef1000 at hp
    omega
  · exact other rfl

theorem Exit.backed (h : Exit w e j b c) : j.backed c.cpu.external := by
  intro p hp
  rw [h.zeroAt hp]
  rfl

theorem Exit.otherBacked {j' : Wipe} (h : Exit w e j b c) (other : j ≠ j')
    (pre : j'.backed b.cpu.external) : j'.backed c.cpu.external := by
  intro p hp
  rw [h.keepOther other p hp]
  exact pre p hp

theorem planWith {P : Check} (pre : Live.Ready w e b) (cur : Cursor j 0 b)
    (issue : ∀ {i k a c o}, Witness w e sig j i k a c o → P k a c o)
    (interrupt : ∀ {i k a}, Cursor j i a → Live.Ready w e (normalized a) →
      Resume.Eligible sig k a →
      ∃ d c o r, Resume.RoundTrip w e sig k a d c o r ∧
        P k a d o ∧ P (k+1) d c r ∧
        (Resume.Pending c ↔ sig (k+1) = some .nmi) ∧
        Live.Ready w e (normalized c) ∧ c.cpu.ES = a.cpu.ES ∧ c.cpu.CR3 = a.cpu.CR3) :
    Resume.PlanCost e sig P j.count start b (Post w e sig j start b) := by
  refine .segment (Inv := Inv w e sig j start b) (G := Resume.Eligible sig)
    (Next := fun i i' => i < j.count ∧ i' = i+1) (Done := fun i => i = j.count)
    (.initial cur pre) ?_ ?_ (fun i => j.count-i) ?_ ?_ ?_
  · intro i k a inv more normal
    obtain ⟨c,o,edge,witness,next,carry⟩ := inv.ordinary more normal
    exact ⟨_,c,o,⟨witness.cur.left,rfl⟩,edge,issue witness,next,carry⟩
  · intro i k a inv more go
    have run := inv.running more
    obtain ⟨d,c,o,r,trip,en,lv,pending,ready,es,root⟩ := interrupt run.cur run.ready go
    refine ⟨_,c,trip.detour en lv,inv.resume more go trip pending ready es root,go.1,?_⟩
    exact fun hit => ⟨k+1,Nat.lt_succ_self _,Nat.lt_succ_self _,pending.mp hit⟩
  · rintro i _ ⟨lt,rfl⟩
    omega
  · rintro i rfl
    exact Nat.sub_self _
  · exact fun done inv => inv.exit done

end Kernel.Proofs.Direct.EntryRestore.Rep.Wipe
