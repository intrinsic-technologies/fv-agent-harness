import Harness.Proofs.HighMainCalls
import Harness.Proofs.HighMainCallsProtectedSpec
import Harness.Proofs.HighMainCertPath
import Harness.Proofs.LibTablesGeneric

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open Launch.Machine (srcEnd)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

section

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s x t : X86.State σ} {i j ret n : Nat}

private theorem preserves (mem : x.external = s.external)
    (called : Code.Invoke s t j ret n) (high : srcEnd + 8 ≤ (stackPtr s).toNat) :
    ProtectedWrite x t := by
  have lo : srcEnd ≤ (stackPtr t).toNat := by have := called.distance; omega
  have delta : Binary.Change x t (stackPtr t).toNat (stackPtr s).toNat :=
    Binary.Change.then (.still mem.symm) called.delta
  exact ⟨Code.preserve delta (.inr (Nat.le_trans (by decide) lo)) (.inr lo),
    LibFoot.GuestStore.above delta (Nat.le_trans (by decide) lo)⟩

private theorem protect (path : ProtectedPath s x i) (edge : CertStep x t)
    (called : Code.Invoke s t j ret n) (high : srcEnd + 8 ≤ (stackPtr s).toNat)
    (ordinary : ProtectedOffset j := by decide) : ProtectedWalk s t := by
  refine path.safe.join (.one edge (preserves path.mem called high) ?_)
  unfold ProtectedTarget
  rw [called.frame.rip]
  exact ⟨ordinary.1,ordinary.2.1,fun eq => (ordinary.2.2 eq).elim⟩

variable [StackModel σ] [Separate σ]

private theorem protectedCheck (p : Saved s 0x4ab5 (n+1) [])
    (high : srcEnd + 8 ≤ (stackPtr s).toNat) :
    ∃ t, ProtectedWalk s t ∧ Code.Invoke s t 0x23aa 0x4ac0 n ∧
      gpr t 7 = (gpr s 15) ∧
      gpr t 6 = ((dword s 12).setWidth 64) ∧
      Keep s t [4,7,6] := by
  have h := savedAt p
  obtain ⟨s1,p1,g1⟩ := (ProtectedPath.start h).edit (op := op4ab5 h.wide) 0x4ab8 7
    (gpr s 15) (pinned4ab5 h.wide) h.ip rfl rfl
  obtain ⟨s2,p2,g2⟩ := p1.edit (op := op4ab8 h.wide) 0x4abb 6
    ((dword s1 12).setWidth 64) (pinned4ab8 h.wide) p1.ip rfl rfl
  obtain ⟨t,edge,called,rest⟩ := checkPrepared p p2.toCertPath
    (by simp only [dword,g2,g1]; rfl)
  exact ⟨t,protect p2 edge called high,called,rest⟩

private theorem protectedPost (p : Saved s 0x4ad1 (n+1) [])
    (high : srcEnd + 8 ≤ (stackPtr s).toNat) :
    ∃ t, (∃ v, ProtectedWalk s v ∧ CertStep v t ∧ ProtectedWrite v t ∧
        v.external = s.external) ∧
      Code.Invoke s t 0x1a82 0x4aed n ∧
      gpr t 7 = Code.access ∧
      gpr t 6 = (gpr s 0) ∧
      gpr t 2 = ((dword s 12).setWidth 64) ∧
      gpr t 3 = 0x100fe7db0 ∧
      gpr t 1 = 0x100fe7db0 ∧
      Keep s t [4,7,6,2,3,1] := by
  have h := savedAt p
  obtain ⟨s1,p1,g1⟩ := (ProtectedPath.start h).edit (op := op4ad1 h.wide) 0x4ad8 7
    Code.access (pinned4ad1 h.wide) h.ip rfl rfl
  obtain ⟨s2,p2,g2⟩ := p1.edit (op := op4ad8 h.wide) 0x4adb 6
    (gpr s1 0) (pinned4ad8 h.wide) p1.ip rfl rfl
  obtain ⟨s3,p3,g3⟩ := p2.edit (op := op4adb h.wide) 0x4ade 2
    ((dword s2 12).setWidth 64) (pinned4adb h.wide) p2.ip rfl rfl
  obtain ⟨s4,p4,g4⟩ := p3.edit (op := op4ade h.wide) 0x4ae5 3
    0x100fe7db0 (pinned4ade h.wide) p3.ip rfl rfl
  obtain ⟨s5,p5,g5⟩ := p4.edit (op := op4ae5 h.wide) 0x4ae8 1
    (gpr s4 3) (pinned4ae5 h.wide) p4.ip rfl rfl
  obtain ⟨t,edge,called,rest⟩ := postPrepared p p5.toCertPath
    (by simp only [dword,g5,g4,g3,g2,g1]; rfl)
  exact ⟨t,⟨s5,p5.safe,edge,preserves p5.mem called high,p5.mem⟩,called,rest⟩

private theorem protectedDeliver (p : Saved s 0x4af5 (n+1) [])
    (high : srcEnd + 8 ≤ (stackPtr s).toNat) :
    ∃ t, ProtectedWalk s t ∧ Code.Invoke s t 0x2bc7 0x4aff n ∧
      gpr t 7 = (gpr s 3) ∧
      gpr t 6 = ((dword s 0).setWidth 64) ∧
      Keep s t [4,7,6] := by
  have h := savedAt p
  obtain ⟨s1,p1,g1⟩ := (ProtectedPath.start h).edit (op := op4af5 h.wide) 0x4af8 7
    (gpr s 3) (pinned4af5 h.wide) h.ip rfl rfl
  obtain ⟨s2,p2,g2⟩ := p1.edit (op := op4af8 h.wide) 0x4afa 6
    ((dword s1 0).setWidth 64) (pinned4af8 h.wide) p1.ip rfl rfl
  obtain ⟨t,edge,called,rest⟩ := deliverPrepared p p2.toCertPath
    (by simp only [dword,g2,g1]; rfl)
  exact ⟨t,protect p2 edge called high,called,rest⟩

end

theorem protectedCalls : ProtectedCalls where
  checkCall := protectedCheck
  postCall := protectedPost
  deliverCall := protectedDeliver
  finishedCall p high := by
    obtain ⟨t,edge,called,keep⟩ := finishedStep p
    exact ⟨t,protect (ProtectedPath.start (savedAt p)) edge called high,called,keep⟩
  rejectCall p high := by
    obtain ⟨t,edge,called,keep⟩ := rejectStep p
    exact ⟨t,protect (ProtectedPath.start (savedAt p)) edge called high,called,keep⟩
  invalidCall p high := by
    obtain ⟨t,edge,called,keep⟩ := invalidStep p
    exact ⟨t,protect (ProtectedPath.start (savedAt p)) edge called high,called,keep⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
