import Kernel.Proofs.RunServiceArrival

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {d : Ena.Device} {s : Kernel.Proofs.Checked.Ena.Step cfg m}
  {h k p : Nat} {live : List RxCompletion} {P : History}
  {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}

theorem Ring.finish (inv : Ring P h live s.nic s.ram)
    (dma : cfg.dma = Kernel.Spec.Layout.c6iMetalLayout.nicDma) (i : Ena.Input) :
    let u := finishRx s i
    frontier u.nic = frontier s.nic ∧ ∃ tail, Ring P h (live ++ tail) u.nic u.ram := by
  have unchanged : ∃ tail, Ring P h (live ++ tail) s.nic s.ram :=
    ⟨[],by simpa using inv⟩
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
      refine ⟨?_,[c],nxt⟩
      change frontier (RunService.publish s.nic (queueState h live.length)) = _
      rw [nxt.count,inv.count,waiting_publish,List.append_assoc,waiting,hc]
      rfl
    · exact ⟨rfl,unchanged⟩
  · exact ⟨rfl,unchanged⟩

abbrev produced (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (i : Nat) :=
  frontier (traceWith e sig b i).nic.dev

def Origin (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (k : Nat) : History :=
  fun p f => ∃ j, j < k ∧ e.rxFrames j = some f ∧ produced e sig b j ≤ p ∧
    ∀ i, j < i → i ≤ k → p < produced e sig b i

theorem Origin.next {f : ByteArray}
    (src : Origin e sig b k p f ∨ (produced e sig b k ≤ p ∧ e.rxFrames k = some f))
    (high : p < produced e sig b (k+1)) : Origin e sig b (k+1) p f := by
  rcases src with ⟨j,lt,arrived,low,owned⟩ | ⟨low,arrived⟩
  · refine ⟨j,by omega,arrived,low,?_⟩
    intro i ji ik
    by_cases last : i = k+1
    · exact last.symm ▸ high
    · exact owned i ji (by omega)
  · refine ⟨k,Nat.lt_succ_self _,arrived,low,?_⟩
    intro i ki ik
    rw [show i = k+1 by omega]
    exact high

theorem Ring.arrival (inv : Ring (Origin e sig b k) h live d m)
    (dma : cfg.dma = Kernel.Spec.Layout.c6iMetalLayout.nicDma) (base : frontier d = produced e sig b k)
    (i : Ena.Input)
    (post : frontier (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d m (e.rxFrames k) i).nic =
      produced e sig b (k+1)) :
    let u := Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg d m (e.rxFrames k) i
    Extended (Origin e sig b (k+1)) h live (produced e sig b k) u.nic u.ram := by
  let Q : History := fun r f =>
    Origin e sig b k r f ∨ (produced e sig b k ≤ r ∧ e.rxFrames k = some f)
  have before : Ring Q h live d m := inv.map (fun _ _ _ src => .inl src)
  obtain ⟨low,tail,nxt⟩ := before.asynchronous dma (e.rxFrames k) i
    (fun _ eq _ le => .inr ⟨base ▸ le,eq⟩)
  refine ⟨base ▸ low,tail,nxt.map ?_⟩
  intro r lt f src
  exact Origin.next src (post ▸ lt)

end Kernel.Proofs.Direct.RunService
