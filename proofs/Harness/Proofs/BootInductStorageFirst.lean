import Harness.Proofs.BootBridge
import Harness.Proofs.IrqCoreClock
import Harness.Proofs.RoleAuthority

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2600000

namespace JobChannel.HTTPS.Agent.BootInduct

open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Spec.Statement
open Kernel.Spec.Execution Kernel.Spec.Elf Kernel.Spec.PageTable Kernel.Spec.World
open Harness.Spec.Runtime Low Low.Channel _root_.JobChannel.Harness.Isolation

variable {r : KernelRun} {k n : Nat} {out : NicResult}

theorem firstUserBefore (user : (r.state n).cpu.CPL = 3) :
    ∃ k ≤ n, FirstUser r.state k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases before : ∃ j < n, (r.state j).cpu.CPL = 3
    · obtain ⟨j,lt,u⟩ := before
      obtain ⟨t,le,first⟩ := ih j lt u
      exact ⟨t,by omega,first⟩
    · exact ⟨n,(Nat.le_refl _),user,fun j lt u => before ⟨j,lt,u⟩⟩

theorem firstUser (kernel : Kernel) (stop : FiniteNmiBursts r) :
    ∃ k, FirstUser r.state k := by
  have o : ScheduledKernel r := ⟨kernel⟩
  obtain ⟨n,_,user,_⟩ := (o.progress stop).1
  obtain ⟨k,_,first⟩ := firstUserBefore (r := r) user
  exact ⟨k,first⟩

def outcome (r : KernelRun) (k : Nat) : NicResult :=
  if ramReadU32 (r.state k).cpu.external KernelLinkMap.pinned.nicOnlineFlag = 1
  then .online else .offline

structure Launch (r : KernelRun) (k : Nat) (out : NicResult) : Prop where
  covered : r.Covered k
  first : FirstUser r.state k
  transport : Transport.initialTopology KernelLinkMap.pinned r.state k
  active : c6iMetalLayout.activeSlotOfCR3 (r.state k).cpu.CR3 = some 0
  mapped : serviceStartPageMapped (r.state k)
  confined : ∀ i, userMappingsConfined (r.state k) i
  status : PublishedStatus r.state r.obs k (decide (out = .online))
  page : ramReadBytes (r.state k).cpu.external privatePage.base 4096 =
    startPage r.world.deviceMac (decide (out = .online))
  cleared : ramReadBytes (r.state k).cpu.external bootScratch.base bootScratch.size =
    littleEndianBytes 0 4096
  device : Device.Attached (r.state 0) (Device.Boot.reset r.world)

theorem launch (kernel : Kernel) (first : FirstUser r.state k) :
    Launch r k (outcome r k) := by
  have cov : r.Covered k := FirstUser.covered first
  have top := (((kernel.confinement.transport r.signals).2 _ _ _ r.boot).2.2 k cov).1 first
  obtain ⟨_,past,atFirst⟩ :=
    kernel.confinement.startupPageConfinement.2 _ _ _ r.boot r.signals k cov
  obtain ⟨_,slot,mapped,all,on,status,page⟩ := atFirst first
  have flag : decide (outcome r k = .online) = on := by
    unfold outcome
    rw [show ramReadU32 (r.state k).cpu.external KernelLinkMap.pinned.nicOnlineFlag =
      (if on then 1 else 0) from status.1]
    cases on <;> decide
  refine ⟨cov,first,top,slot,mapped,all,?_,?_,(past ⟨k,(Nat.le_refl _),first.1⟩).1,
    Device.Boot.launch r⟩
  · rw [flag]; exact status
  · rw [flag]; exact page

theorem launch_fromBoot (kernel : Kernel) (stop : FiniteNmiBursts r) :
    ∃ k, Launch r k (outcome r k) := by
  obtain ⟨k,first⟩ := firstUser kernel stop
  exact ⟨k,launch kernel first⟩

theorem Launch.permissions (s : Launch r k out) (i : Fin 16) (live : i.val < 3) :
    cap (r.state k).cpu.external i = (if i.val = 0 then 1 else 0) ∧
    files (r.state k).cpu.external i = (if i.val = 1 then 1 else 0) ∧
    fork (r.state k).cpu.external i = (if i.val = 1 then 1 else 0) := by
  have role := s.transport.2.2.1 i
  rw [ite_eq_left live] at role
  obtain ⟨_,_,le,_,hist⟩ := role.1
  obtain ⟨_,_,_,perms⟩ := hist k le (Nat.le_refl _)
  unfold cap files fork
  rw [Roles.procAddr_eq]
  exact perms

theorem Launch.descriptors (s : Launch r k out) : Roles.descriptors (r.state k).cpu.external := by
  intro i fd
  rw [Roles.procAddr_eq]
  exact s.transport.2.2.2.1 i fd

theorem Launch.opened (s : Launch r k out)
    (free : ∀ i : Fin 16, 3 ≤ i.val → cap (r.state k).cpu.external i = 0) :
    Open (r.state k).cpu.external := by
  have marks (i : Fin 16) (fd : Fin 32) :
        handle (r.state k).cpu.external i fd = (port i.val fd.val).map marked := by
      have eq := s.descriptors i fd
      change number (r.state k).cpu.external i fd = _ at eq
      simp only [descriptor] at eq
      have encoding : ∀ t : Fin 9,
          let d := (if t.val = 0 then 0 else (0x20000 + t.val).toUInt32 : UInt32)
          resolve (d.toNat % 65536) ((d.toNat / 65536) % 256) =
            resolve t.val (if t.val = 0 then 0 else 2) := by decide
      have small : fdAt i.val fd.val < 9 := by unfold fdAt; split <;> decide
      rw [handle,eq]
      exact (encoding ⟨_,small⟩).trans (resolve_boot _ _)
  refine ⟨marks,?_,?_,?_,?_,fun i lt => (s.permissions i lt).2⟩
  · intro i
    obtain ⟨a,b,c,d,_⟩ := s.transport.2.2.2.2.2 i
    simp only [file,fileAddr_eq i,a,b,c,d,fileAt,ite_eq_left i.isLt]
    have convert : ∀ j : Fin 8,
        (3+j.val%2).toUInt32.toNat = 3+j.val%2 ∧ (j.val/2).toUInt32.toNat = j.val/2 ∧
        (j.val%2).toUInt32.toNat = j.val%2 := by decide
    rw [(convert i).1,(convert i).2.1,(convert i).2.2]
    rfl
  · intro i
    rw [ring_eq]
    exact s.transport.2.2.2.2.1 i
  · intro i
    have role := s.transport.2.2.1 i
    unfold state
    rw [Roles.procAddr_eq]
    split at role
    · rw [ite_eq_left (by assumption)]; exact role.2
    · rw [ite_eq_right (by assumption)]; exact role
  · intro i
    by_cases lt : i.val < 3
    · exact (s.permissions i lt).1
    · rw [ite_eq_right (by omega)]
      exact free i (by omega)

end JobChannel.HTTPS.Agent.BootInduct
