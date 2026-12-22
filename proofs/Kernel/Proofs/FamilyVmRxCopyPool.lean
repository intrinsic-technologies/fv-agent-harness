import Kernel.Proofs.RunServiceRelease

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.Guarantees
open scoped Service
open Service.Shadow (Upon)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

openEnaInternals

section device
variable {cfg : Ena.Config} {m n : Ram} {s t : Kernel.Proofs.Checked.Ena.Step cfg m} {d : Ena.Device}
  {h lo r i : Nat} {live S : List RxCompletion} {c : RxCompletion} {P : History}

def Keeps (S live : List RxCompletion) (d : Ena.Device) : Prop :=
  ∃ more, live ++ waiting d = S ++ more

theorem Keeps.self (live : List RxCompletion) (d : Ena.Device) :
    Keeps (live ++ waiting d) live d :=
  ⟨[],(List.append_nil _).symm⟩

theorem Keeps.mem (k : Keeps S live d) (hc : c ∈ S) : c ∈ live ++ waiting d := by
  obtain ⟨more,eq⟩ := k
  rw [eq]
  exact List.mem_append_left _ hc

theorem Ring.finishK (inv : Ring P h live s.nic s.ram) (keep : Keeps S live s.nic)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (i : Ena.Input) :
    let u := finishRx s i
    frontier u.nic = frontier s.nic ∧
      ∃ tail, Ring P h (live ++ tail) u.nic u.ram ∧ Keeps S (live ++ tail) u.nic := by
  have unchanged : ∃ tail, Ring P h (live ++ tail) s.nic s.ram ∧ Keeps S (live ++ tail) s.nic :=
    ⟨[],by simpa using inv,by simpa using keep⟩
  simp only [finishRx]
  split
  · rename_i c q hc hq
    split
    · rename_i go
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at go
      have prod : c.producer = q.head := go.1.1.1.2
      obtain rfl := Option.some.inj (hq.symm.trans inv.queue)
      rw [cq_nic,cq_ram dma _ _ rfl rfl]
      have nxt := inv.publish hc prod
      refine ⟨?_,[c],nxt,?_⟩
      · change frontier (RunService.publish s.nic (queueState h live.length)) = _
        rw [nxt.count,inv.count,waiting_publish,List.append_assoc,waiting,hc]
        rfl
      · change Keeps S (live ++ [c]) (RunService.publish s.nic (queueState h live.length))
        obtain ⟨more,eq⟩ := keep
        refine ⟨more,?_⟩
        rw [waiting_publish,← eq,waiting,hc]
        simp
    · exact ⟨rfl,unchanged⟩
  · exact ⟨rfl,unchanged⟩

end device
end Kernel.Proofs.Direct.RunService

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.Guarantees
open scoped Service
open Service.Shadow (Upon)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

openEnaInternals

section repost
variable {cfg : Ena.Config} {m : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m}
  {h r : Nat} {c : RxCompletion} {live : List RxCompletion} {P : History} {data : ByteArray}

theorem Owned.repostK (a : Owned P h (c :: live) r s) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (rd : readBytes s.ram (NetRun.rxEntry (h+32)) 16 = some data)
    (wire : RxPost.Wire (h+32) c.id data) :
    Owned P (h+1) live r (ioNotify s false ((h+33)%65536)) ∧
      waiting (ioNotify s false ((h+33)%65536)).nic = waiting s.nic := by
  refine ⟨a.repost dma rd wire,?_⟩
  simp only [ioNotify,Id.run,pure,Bool.false_eq_true,↓reduceIte]
  repeat' first | rfl | split

end repost

end Kernel.Proofs.Direct.RunService
