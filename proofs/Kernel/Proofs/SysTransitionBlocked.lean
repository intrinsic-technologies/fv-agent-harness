import Kernel.Proofs.SysTransitionPark
import Kernel.Proofs.SlotModelFresh
import Kernel.Proofs.SysTransitionRetryPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.Schedule (procTF cell)
open Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {s : TraceStates} {b c d : PlatformState} {j k l n : Nat} {sp : Addr} {x : View}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {m : Ram}

omit [Kernel.Proofs.NetworkConfig] in
theorem serviceSaved (m : Ram) (r : Nat) (small : r < 22) :
    procWord 0 m r = ramReadU64 m (cell (procTF 0) r) := by
  let bus : Uart.Bus := ⟨m,0,[],[]⟩
  have lo := (savedInside 0 r small).1
  exact (BusMemory.load_ram bus _ 64 lo).symm.trans (BusMemory.load_word bus _ lo)

omit [Kernel.Proofs.NetworkConfig] in
theorem retryFields :
    RetryWords 0 b m ↔
      ramReadU64 m (Transport.proc lm 0 + bump lm.procSavedRaxOff) = regRax b.cpu ∧
      ramReadU64 m (Transport.proc lm 0 + bump lm.procSavedRdiOff) = regRdi b.cpu ∧
      ramReadU64 m (Transport.proc lm 0 + bump lm.procSavedRsiOff) = regRsi b.cpu ∧
      ramReadU64 m (Transport.proc lm 0 + bump lm.procSavedRdxOff) = regRdx b.cpu := by
  change RetryWords 0 b m ↔
    ramReadU64 m (cell (procTF 0) 14) = _ ∧ ramReadU64 m (cell (procTF 0) 9) = _ ∧
    ramReadU64 m (cell (procTF 0) 10) = _ ∧ ramReadU64 m (cell (procTF 0) 11) = _
  rw [← serviceSaved m 14 (by decide),← serviceSaved m 9 (by decide),
    ← serviceSaved m 10 (by decide),← serviceSaved m 11 (by decide)]
  exact ⟨fun h => ⟨h.ax,h.di,h.si,h.dx⟩,fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩

structure Waiting (s : TraceStates) (j k : Nat) : Prop where
  earlier : j < k
  entered : Transport.entered pin s j 0
  service : Transport.service lm s j
  allowed : (regRax (s j).cpu).toNat ∈ [0,1,2,3,30]
  away : ∀ t, j < t → t ≤ k → (s t).cpu.CPL = 3 → ¬ Transport.active (s t) 0
  state : field (s k) 0 lm.procStateOff = 2
  words : RetryWords 0 (s j) (s k).cpu.external

theorem Waiting.later (h : Waiting s j k) (le : k ≤ l)
    (away : ∀ t, k < t → t ≤ l → (s t).cpu.CPL = 3 → ¬ Transport.active (s t) 0)
    (state : field (s l) 0 lm.procStateOff = 2)
    (fr : Frame (SavedFrame 0) (s k).cpu.external (s l).cpu.external) :
    Waiting s j l := by
  refine ⟨Nat.lt_of_lt_of_le h.earlier le,h.entered,h.service,h.allowed,?_,state,h.words.frame fr⟩
  intro t lo hi
  rcases Nat.lt_or_ge k t with after | before
  · exact away t after hi
  · exact h.away t lo before

theorem Waiting.blockedOriginal (h : Waiting s j k) (a : AtRetry 0 sp x (view (s k)))
    (orig : Transport.original lm s k 0) (kernel : (s k).cpu.CPL = 0) (active : Transport.active (s k) 0) :
    Transport.blockedRetry lm pin s k := by
  refine ⟨orig,j,k,h.earlier,Nat.le_refl _,h.entered,h.service,a.pc,a.proc,h.allowed,h.away,?_⟩
  intro t lo hi
  have : t = k := by omega
  subst t
  exact ⟨kernel,active,h.state,retryFields.mp h.words⟩

theorem blockedNext (h : Transport.blockedRetry lm pin s k)
    (roles : Frame RoleBytes (s k).cpu.external (s (k+1)).cpu.external)
    (tf : Frame (SavedFrame 0) (s k).cpu.external (s (k+1)).cpu.external)
    (root : (s (k+1)).cpu.CR3 = (s k).cpu.CR3) (kernel : (s (k+1)).cpu.CPL = 0) :
    Transport.blockedRetry lm pin s (k+1) := by
  obtain ⟨orig,a,u,lt,le,entry,svc,pc,proc,nr,away,history⟩ := h
  obtain ⟨_,active,state,saved⟩ := history k le (Nat.le_refl _)
  have now : field (s (k+1)) 0 lm.procStateOff = 2 :=
    Eq.trans (role_eq roles 0 (off := 688) (by decide) (by decide)) state
  have same := same_fields (i := 0) (fun _ lo hi => role_eq roles 0 (by omega) hi)
  have args := ((retryFields (b := s a) (m := (s k).cpu.external)).mpr saved).frame tf
  refine ⟨extend_boot orig (.inr now) same,a,u,lt,by omega,entry,svc,pc,proc,nr,?_,?_⟩
  · intro t lo hi user
    by_cases early : t ≤ k
    · exact away t lo early user
    have : t = k+1 := by omega
    subst t
    rw [kernel] at user
    contradiction
  · intro t lo hi
    by_cases early : t ≤ k
    · exact history t lo early
    have : t = k+1 := by omega
    subst t
    refine ⟨kernel,?_,now,retryFields.mp args⟩
    unfold Transport.active
    rw [root]
    exact active

end Kernel.Proofs.Direct.SlotModel.SysTransition
