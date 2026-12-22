import Kernel.Proofs.RoleLoaderServiceCode
import Kernel.Proofs.HighCertHuge
import Kernel.Proofs.RegistryPCBoundary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RoleLoader
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.PageTable
open Kernel.Spec.Execution Registry
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

def ProgramData (i : Fin 16) := Window (c6iMetalLayout.slotBase i).toNat 0x2000007

def StackJournal (i : Fin 16) (J : Addr → UInt8 → Prop) (p : Addr) (v : UInt8) :=
  J p v ∧ ¬ ProgramData i p

variable {w : InitialWorld} {m : Ram} {p va len q : Addr} {i : Fin 16} {v : UInt8}
  {J : Addr → UInt8 → Prop} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {a b : PlatformState} {o : StepObs}

omit [Kernel.Proofs.NetworkConfig] in
theorem ProgramData.high (hp : ProgramData i p) : ¬ Workspace p := by
  have low : 47*2^30 ≤ (c6iMetalLayout.slotBase i).toNat := (c6iMetalLayout_slotBounds i).1
  unfold ProgramData Window at hp
  unfold Workspace
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem StackJournal.protects (safe : HighCert.Protects w J) :
    HighCert.Protects w (StackJournal i J) :=
  fun _ _ hp => safe _ _ hp.1

omit [Kernel.Proofs.NetworkConfig] in
theorem StackJournal.of_rx (tree : UserState.Tree m i) (fit : OnStack va len)
    (log : ∀ a v, (c6iMetalLayout.slotRange i).contains a → J a v)
    (written : HighCopy.RxLog m i va q len.toNat p v) : StackJournal i J p v := by
  obtain ⟨off,lt,hit,_⟩ := written
  refine ⟨log _ _ (userByteAddress_in_slot hit),?_⟩
  obtain ⟨lo,_,hi⟩ := fit
  let addr := bump (va.toNat+off)
  have eq : addr.toNat = va.toNat+off := addr_nat (by omega)
  have small : UserMap.Small addr := ⟨by omega,by omega⟩
  rw [← eq] at hit
  have pos := small_byte_nat tree small hit
  unfold ProgramData Window
  omega

theorem StackJournal.trace {D : Addr → Prop}
    (h : HighCert.Trace D (StackJournal i J) w e sig k a b o) :
    HighCert.Trace D J w e sig k a b o := by
  cases h with
  | enter ready trip => exact .enter ready trip
  | leave ready trip => exact .leave ready trip
  | issue s =>
    obtain ⟨t,raw,serv⟩ := s.bus
    exact .issue ⟨s.ready,s.clear,s.site.logMono (fun _ _ hp => hp.1),s.ip,s.same,s.guard,
      t,⟨raw.uniform,raw.allowed,fun p v mem out => (raw.recorded p v mem out).1,raw.raw⟩,serv⟩

theorem StackJournal.framed (h : PC.framed (PC.Tracked (StackJournal i J) w e sig) k a b o) :
    PC.framed (PC.Tracked J w e sig) k a b o := by
  obtain ⟨⟨⟨⟨mixed,live⟩,evidence⟩,tables⟩,skip⟩ := h
  exact ⟨⟨⟨⟨mixed.imp_right StackJournal.trace,live⟩,
    evidence.imp_right StackJournal.trace⟩,tables⟩,skip⟩

end Kernel.Proofs.Direct.RoleLoader
