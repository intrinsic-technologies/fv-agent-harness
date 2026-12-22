import Harness.Spec.Tools.Observable
import Harness.Proofs.FamilyChoice

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessToolFiles

open X86.Machine Kernel.Spec.Platform Kernel.Spec.Layout Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Harness.Spec.Headline Harness.Spec.Headline.ToolIO
open JobChannel.HTTPS.Agent
open JobChannel.HTTPS.Agent.KernelRamfs (INO_HOST_KEY)

private theorem denied {m : Ram} {user want : Nat}
    (owner : Files.owner m 2 = 0) (mode : Files.mode m 2 = 0o100400)
    (unprivileged : user ≠ 0) (nonempty : 0 < want) :
    KernelRamfs.perm m INO_HOST_KEY user want = false := by
  change KernelRamfs.uid m INO_HOST_KEY = 0 at owner
  change KernelRamfs.mode m INO_HOST_KEY = 0o100400 at mode
  rw [KernelRamfs.perm, owner, ite_eq_right unprivileged, mode]
  change ((0 : Nat) &&& want == want) = false
  simp [Ne.symm (Nat.ne_of_gt nonempty)]

private theorem outside_key : ¬ ∃ parts,
    keyPath = JobChannel.Harness.literal "work" :: parts := by
  rintro ⟨_, equal⟩
  have name : JobChannel.Harness.literal "secret" = JobChannel.Harness.literal "work" :=
    (List.cons.inj equal).1
  have unequal : ([115,101,99,114,101,116] : List UInt8) ≠ [119,111,114,107] := by decide
  exact unequal name

theorem key_at_cut {r : KernelRun} {k n : Nat}
    (outside : FilesOutsideWorkUnchanged r k n)
    (atBoot : Files.AtPath (fsRam r k) keyPath 2)
    (attrs : Files.generation (fsRam r k) 2 = 3 ∧ Files.owner (fsRam r k) 2 = 0 ∧
      Files.mode (fsRam r k) 2 = 0o100400)
    (payload : Files.contents (fsRam r k) 2 = (r.world.payload 3).data.toList)
    (descriptions : (r.state (k+n)).cpu.CPL = 3 →
      ∀ o, KernelRamfs.kind (fsRam r (k+n)) o = 1 → KernelRamfs.obj (fsRam r (k+n)) o ≠ 2)
    (users : (r.state (k+n)).cpu.CPL = 3 → ∀ p, Transport.live link (r.state (k+n)) p →
      Transport.procField link (r.state (k+n)) p link.procUidOff ≠ 0) :
    KeyAt r (k+n) := by
  have keep := outside keyPath outside_key 2
  obtain ⟨generation, mode, owner, bytes⟩ := keep.2 atBoot
  have id := generation.trans attrs.1
  have uid := owner.trans attrs.2.1
  have md := mode.trans attrs.2.2
  refine ⟨keep.1.mpr atBoot, congrArg BitVec.toNat id, uid, md, bytes.trans payload,
    fun _ positive => denied uid md (by decide) positive, ?_⟩
  intro user
  refine ⟨descriptions user, ?_⟩
  intro p live
  have nz : KernelRamfs.procUid (fsRam r (k+n)) p ≠ 0 := by
    rw [KernelRamfs.procUid, Spec.Runtime.Roles.procAddr_eq]
    intro zero
    exact users user p live (UInt32.toNat_inj.mp zero)
  exact ⟨denied uid md nz (by decide), denied uid md nz (by decide)⟩

end Harness.Proofs.ProcessToolFiles
