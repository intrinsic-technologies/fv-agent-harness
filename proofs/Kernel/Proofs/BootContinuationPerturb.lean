import Kernel.Proofs.BootContinuationDevice
import Kernel.Proofs.UserInstrReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.GrubBoot (Suffix)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {w : InitialWorld} {source tail : PlatformEnv} {s : GrubBoot.State}
  {x y : PlatformState} {u v t : BusCpu} {original m n : Ram} {sig : SignalSchedule} {k : Nat}

def Replayed (w : InitialWorld) (older : Events) (m : Ram) (t u : BusCpu) : Prop :=
  u = {t with traceEventsRev := t.traceEventsRev ++ older, external := u.external} ∧
  u.external.storesRev = t.external.storesRev ∧
  u.external.writesRev = t.external.writesRev ∧
  AgreeOn (regular w) u.external.ram t.external.ram ∧
  AgreeOutside (regular w) u.external.ram m

def Reexec (w : InitialWorld) (e : PlatformEnv) (y : PlatformState) (t : BusCpu) : Prop :=
  letI : Bindings := bindAt e y
  ∀ (older : Events) (m : Ram) (st : UInt8), AgreeOn (regular w) m y.cpu.external →
    ∃ u, X86.Machine.step (UserInstr.perturb (input e y) st m older) = some (.next u) ∧
      Replayed w older m t u

omit [Kernel.Proofs.NetworkConfig] in
theorem BusPair.ofReplayed
    (left : Replayed w s.cpu.traceEventsRev m t u) (right : Replayed w [] n t v)
    (same : AgreeOn (DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w) m n)
    (outside : AgreeOutside (DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w) m original) :
    BusPair w s original u v := by
  obtain ⟨l,ls,lw,lm,lo⟩ := left
  obtain ⟨r,rs,rwrt,rm,ro⟩ := right
  rw [List.append_nil] at r
  have ut : u.traceEventsRev = t.traceEventsRev ++ s.cpu.traceEventsRev :=
    congrArg (fun a : BusCpu => a.traceEventsRev) l
  have vt : v.traceEventsRev = t.traceEventsRev := by
    have projection := congrArg (fun a : BusCpu => a.traceEventsRev) r
    exact projection
  refine ⟨by rw [ut,vt],?_,lw.trans rwrt.symm,ls.trans rs.symm,?_,?_⟩
  · rw [ut,r]
    exact l
  · intro p hp
    by_cases io : MmioMemory w p
    · have away : ¬ regular w p := fun h => h.2 io
      exact (lo p away).trans ((same p hp).trans (ro p away).symm)
    · exact (lm p ⟨hp,io⟩).trans (rm p ⟨hp,io⟩).symm
  · exact fun p hp => (lo p (fun h => hp h.1)).trans (outside p hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem Rel.perturb (rel : Rel w s original x y) (suffix : Suffix source tail s)
    (m : Ram) (st : UInt8) :
    ({x.cpu with external := Uart.Bus.mk m st [] []} : BusCpu) =
      UserInstr.perturb (input tail y) st m s.cpu.traceEventsRev := by
  have eq := congrArg (fun q : BusCpu => {q with external := Uart.Bus.mk m st [] []})
    (rel.inputSuffix suffix)
  exact eq

omit [Kernel.Proofs.NetworkConfig] in
theorem Rel.reexec (rel : Rel w s original x y) (suffix : Suffix source tail s)
    (xs : Reexec w tail y t) : Attempt w s original source tail x y := by
  apply rel.attemptOfVariants suffix
  intro m n st _ off same outside
  have rg : AgreeOn (regular w) n y.cpu.external := fun p hp => off p hp.2
  have lg : AgreeOn (regular w) m y.cpu.external :=
    fun p hp => (same p hp.1).trans (rg p hp)
  obtain ⟨a,ha,la⟩ := xs s.cpu.traceEventsRev m st lg
  obtain ⟨b,hb,rb⟩ := xs [] n st rg
  refine ⟨a,b,?_,?_,BusPair.ofReplayed la rb same outside⟩
  · rw [show bindAt source x = bindAt tail y from rel.bindings suffix]
    letI : Bindings := bindAt tail y
    change X86.Machine.step ({x.cpu with external := Uart.Bus.mk m st [] []} : BusCpu) =
      some (.next a)
    rw [rel.perturb suffix]
    exact ha
  · rw [UserInstr.perturb_nil] at hb
    exact hb

theorem ModelReplay.reexec (xs : Reexec w tail (raiseSignal (sig k) y) t) :
    ModelReplay w tail sig k y :=
  fun h => (h.rel.raise (sig k)).reexec h.suffix xs

theorem ModelReplay.userGap (gap : UserGap tail (raiseSignal (sig k) y))
    (tag : let a := raiseSignal (sig k) y
           letI : Bindings := bindAt tail a
           ∀ (m : Ram) (older : Events), AgreeOn (DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w) m a.cpu.external →
             Tagged (UserInstr.perturb (input tail a) (tail.uartStatus a.stepNum) m older)) :
    ModelReplay w tail sig k y := by
  obtain ⟨user,cs,_⟩ := (userGap_iff_raw tail _).mp gap
  exact fun h => (h.rel.raise (sig k)).tagged h.suffix user cs tag

end Kernel.Proofs.Direct.BootPair
