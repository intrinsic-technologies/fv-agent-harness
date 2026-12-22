import Kernel.Proofs.ChildDataEffect

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
namespace Kernel.Proofs.Direct.ChildData
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.PrepCopy
open Kernel.Proofs.Direct.ProcessPipeCall (tailAt)

private theorem headerRecord {b : Addr} (h : ∃ q : Fin 16, Window (0x212960 + 4120*q.val) 12 b) :
    FsRun.Records b := by
  obtain ⟨q,h⟩ := h
  unfold Window at h
  unfold FsRun.Records
  omega

private theorem headersAfterStore {bits : Nat} {addr : Addr} {v : BitVec bits} {x y r : Ram}
    (pre : Frame FsRun.Records r x) (post : Frame FsRun.Records (memStore r addr v) y)
    (bound : addr.toNat + bits/8 ≤ 2^64)
    (miss : ∀ q : Fin 16, addr.toNat + bits/8 ≤ 0x212960 + 4120*q.val ∨
      0x212960 + 4120*q.val + 12 ≤ addr.toNat) :
    Frame (fun b => ∃ q : Fin 16, Window (0x212960 + 4120*q.val) 12 b) x y := by
  refine Frame.trans (Frame.afterWrite r addr v
    (P := fun b => ∃ q : Fin 16, Window (0x212960 + 4120*q.val) 12 b)
    (fun b h => (pre b (headerRecord h)).symm) bound ?_) (post.mono fun _ h => headerRecord h)
  rintro b ⟨q,h⟩ lo hi
  unfold Window at h
  have := miss q
  omega

theorem Effect.headers {p : Fin 16} {n t : Nat} {m : Ram} {a c : PlatformState} {o : StepObs}
    (hit : Effect p n m t a c o) :
    Frame (fun b => ∃ q : Fin 16, Window (0x212960 + 4120*q.val) 12 b) a.cpu.external c.cpu.external := by
  cases hit with
  | still fr => exact fr.mono fun _ h => headerRecord h
  | @put i r v _ _ _ _ pre post =>
    unfold tailAt at post
    have data := Pipe.data_nat p
    have addr := Pipe.ring_nat p (Pipe.head m p + Pipe.count m p) i
    exact headersAfterStore pre post (by omega) fun q => by omega
  | raise _ _ _ _ pre post =>
    unfold Pipe.writeRam at post
    have ptr := Pipe.count_nat p
    exact headersAfterStore pre post (by omega) fun q => by omega

end Kernel.Proofs.Direct.ChildData
