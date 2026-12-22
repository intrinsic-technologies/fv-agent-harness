import Harness.Proofs.ProcessToolsEntry
import Harness.Proofs.ProcessToolsParser
import Harness.Proofs.ProcessToolsSites
import Harness.Proofs.ProcessToolsVisits
import Harness.Proofs.ProcessSlotEffect

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (User FirstVisit Next Unchanged)
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open ToolsShared ToolsTrace Harness.Spec.Runtime Harness.Spec.Headline
open Harness.Proofs.ProcessSlotTransport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n j l i : Nat} {p : Fin 16} {s t : CPU}
  {x y : PlatformState} {f : _root_.JobChannel.Harness.Frame}

theorem window_address (p : Fin 16) (v : BitVec 64) :
    KernelRamfs.userByte p v 0 = slotByte p v.toNat := by
  rw [KernelRamfs.userByte,Nat.add_zero]
  rfl

private theorem fits {v : Nat} (h : Window.IsMapped pages v) :
    (BitVec.ofNat 64 v).toNat = v := by
  have hi : v < 2^32 + 2^26 := h.2.1
  exact Nat.mod_eq_of_lt (by omega : v < 2^64)

theorem Mappings.window (h : Mappings x p) : WindowMapped pages p x.cpu.external := by
  intro v live
  have atV := h (BitVec.ofNat 64 v) (by rwa [fits live])
  rw [window_address,fits live] at atV
  exact atV

theorem window_mappings (h : WindowMapped pages p x.cpu.external) : Mappings x p := by
  intro v live
  rw [window_address]
  exact h _ live

def knownAt (s : CPU) : Nat → Bool := (needed s.RIP).getLsbD

structure Sample (r : KernelRun) (j : Nat) (p : Fin 16) (s : CPU) : Prop where
  user : User r.state j p
  root : (r.state j).cpu.CR3 = c6iMetalLayout.slotPml4 p
  maps : Mappings (r.state j) p
  ready : ReadyToStep s
  equal : Agree p (knownAt s) s (r.state j)

theorem Sample.ip (h : Sample r j p s) : (r.state j).cpu.RIP = s.RIP := h.equal.regs.rip.symm

theorem Sample.rax (h : Sample r j p s) : (r.state j).cpu.GPR[0] = gpr s 0 :=
  (h.equal.regs.gpr 0).symm

theorem Sample.rbx (h : Sample r j p s) : (r.state j).cpu.GPR[3] = gpr s 3 :=
  (h.equal.regs.gpr 3).symm

theorem Sample.project (h : Sample r j p s) : At r j p {s with GPR := (r.state j).cpu.GPR} := by
  refine ⟨h.user.1,h.root,h.ip,rfl,?_⟩
  intro x live
  rw [window_address]
  have eq := h.equal.bytes _ live
  rw [BitVec.ofNat_toNat] at eq
  exact eq.symm

theorem Sample.decoded (h : Sample r j 1 s) (now : ToolIO.Current r k j i f)
    (verdict : Verdict s f) : ToolIO.Decoded r k j := by
  apply observed _ h.project h.maps now
  refine ⟨verdict.mem,?_,verdict.len,verdict.input,?_,verdict.result⟩
  · change (r.state j).cpu.GPR[3].toNat = _
    rw [h.rbx]
    exact verdict.tag
  · change (r.state j).cpu.GPR[0] = _
    rw [h.rax]
    exact verdict.decision

private theorem vectors_ip (s : CPU) (r : KernelRun) (j : Nat) :
    (withVectors s r j).RIP = s.RIP := by simp only [withVectors]

private theorem vectors_regs (s : CPU) (r : KernelRun) (j : Nat) :
    (withVectors s r j).GPR = s.GPR := by simp only [withVectors]

private theorem vectors_mem (s : CPU) (r : KernelRun) (j : Nat) :
    (withVectors s r j).external = s.external := by simp only [withVectors]

theorem sample_of_resume (here : At r j p s) (user : User r.state j p)
    (live : Mappings (r.state j) p) (ok : ReadyToStep s) (zero : needed s.RIP = 0) :
    Sample r j p (withVectors s r j) := by
  have ready := withVectors_ready (s := s) ok r j
  have ip := (vectors_ip s r j).trans here.ip.symm
  refine ⟨user,here.root,live,ready,?_⟩
  rw [knownAt,vectors_ip,zero]
  refine ⟨⟨ip,?_,?_,?_,rfl⟩,?_⟩
  · intro g
    rw [vectors_regs,here.regs]
  · intro m t
    have on : (0 : BitVec 64).getLsbD m = true := t.2
    simp at on
  · intro g
    exact withVectors_xmm s r j ⟨g.val,by omega⟩
  · intro v hv
    have eq := here.ram (BitVec.ofNat 64 v) (by rwa [fits hv])
    rw [window_address,fits hv] at eq
    rw [vectors_mem]
    exact eq.symm

theorem sampleGuest (user : User r.state j 1) (here : At r j 1 (guest r j))
    (maps : Mappings (r.state j) 1) (ip : (guest r j).RIP = Startup.entry) :
    Sample r j 1 (guest r j) := by
  have zero : needed (guest r j).RIP = 0 := by rw [ip]; kernel_rfl
  refine ⟨user,here.root,maps,guestReady _ _,⟨here.ip.symm,fun _ => rfl,?_,?_,rfl⟩,?_⟩
  · intro m t
    have on : (needed (guest r j).RIP).getLsbD m = true := t.2
    simp [zero] at on
  · intro g
    exact withVectors_xmm _ r j ⟨g.val,by omega⟩
  · intro v hv
    have eq := here.ram (BitVec.ofNat 64 v) (by rwa [fits hv])
    rw [window_address,fits hv] at eq
    exact eq.symm

theorem first_sample (pv : ToolsView r k n)
    (pin : r.world.elfTools = ToolsElf.image) (lo : k ≤ j) (hi : j ≤ k+n)
    (first : FirstVisit r.state 1 j) :
    Sample r j 1 (guest r j) ∧ (guest r j).RIP = Startup.entry ∧
      stackPtr (guest r j) = 0x103feffc0 ∧ Loaded (guest r j).external := by
  obtain ⟨here,maps,_,_,ip,sp,loaded⟩ := firstGuest pv pin lo hi first
  exact ⟨sampleGuest first.1 here maps ip,ip,sp,loaded⟩

theorem Sample.interrupt (h : Sample r j p s) (user : User r.state l p)
    (root : (r.state l).cpu.CR3 = c6iMetalLayout.slotPml4 p)
    (rest : ResumesAs (r.state j).cpu (r.state l).cpu)
    (keep : Unchanged p (r.state j) (r.state l)) : Sample r l p s := by
  obtain ⟨_,ip,gprs,flags,vec,_⟩ := rest
  refine ⟨user,root,h.maps.frame keep,h.ready,⟨h.equal.regs.rip.trans ip.symm,?_,?_,?_,?_⟩,?_⟩
  · intro g
    rw [gprs]
    exact h.equal.regs.gpr g
  · intro m t
    have clear : (~~~RF_MASK).getLsbD m = true := by
      have mem := t.1
      simp only [flagBits,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have bits := congrArg (fun v : BitVec 64 => v.getLsbD m) flags
    change ((_ &&& ~~~RF_MASK) : BitVec 64).getLsbD m = (_ &&& ~~~RF_MASK).getLsbD m at bits
    simp only [BitVec.getLsbD_and,clear,Bool.and_true] at bits
    exact (h.equal.regs.flags _ t).trans bits.symm
  · intro g
    rw [vec.1]
    exact h.equal.regs.xmm g
  · exact h.equal.regs.mxcsr.trans vec.2.2.1.symm
  · intro v hv
    exact (h.equal.bytes _ hv).trans
      (keep.bytes _ (Kernel.Spec.PageTable.userByteAddress_in_slot (h.maps.window _ hv)) (fun bad => bad)).symm

end JobChannel.HTTPS.Agent.ProcessTools
