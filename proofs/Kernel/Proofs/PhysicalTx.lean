import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.CheckedRefinement
import Kernel.Proofs.PhysicalPublished
import Kernel.Proofs.DmaRunInspect
import Kernel.Proofs.Checked.Egress
import Kernel.Spec.Guarantees.Security

namespace Kernel.Proofs.Refinement

open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.PinnedKernel

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {w : InitialWorld} {lm : KernelLinkMap} {art : KernelArtifact}
  {j k p id : Nat} {f : ByteArray}

namespace Match

theorem publishedCount (h : Match e sig b) (cov : CoveredPrefix e sig b k) :
    Tx.publishedCount (obsWith e sig b) k =
      Tx.publishedCount (Checked.Execution.obsWith e sig b) k := by
  unfold Tx.publishedCount prefixEventCount
  apply congrArg List.length
  apply Direct.PhysicalBoot.prefix_eq
  intro i hi
  rw [h.obs (cov.mono hi)]

theorem emittedCount (h : Match e sig b) (cov : CoveredPrefix e sig b k) :
    Tx.emittedCount (obsWith e sig b) k =
      Tx.emittedCount (Checked.Execution.obsWith e sig b) k := by
  unfold Tx.emittedCount prefixEventCount
  apply congrArg List.length
  apply Direct.PhysicalBoot.prefix_eq
  intro i hi
  rw [h.obs (cov.mono hi)]

theorem charge (h : Match e sig b) (cov : CoveredPrefix e sig b k) {lo frame byte len : Nat}
    (src : Tx.TxChargeAt lm (Checked.Execution.traceWith e sig b) lo k frame byte len) :
    Tx.TxChargeAt lm (traceWith e sig b) lo k frame byte len := by
  have hf := src.2.1
  have hb := src.2.2.1
  have eq : ∀ i ≤ k, traceWith e sig b i = Checked.Execution.traceWith e sig b i :=
    fun _ hi => h.state (cov.mono hi)
  simpa (disch := omega) only [Tx.TxChargeAt, eq] using src

private theorem validation (h : Match e sig b) (cov : CoveredPrefix e sig b (j+1))
    (src : Tx.validated lm art w (Checked.Execution.traceWith e sig b)
      (Checked.Execution.obsWith e sig b) j id f) :
    Tx.validated lm art w (traceWith e sig b) (obsWith e sig b) j id f := by
  obtain ⟨ok,call,verdict,frame,byte,lt,charged,rest⟩ := src
  have v := charged.1
  have u := charged.2.1
  have t := charged.2.2.1
  refine ⟨ok,call,verdict,frame,byte,lt,h.charge (cov.mono (Nat.le_succ j)) charged,?_⟩
  have eq : ∀ i ≤ j, traceWith e sig b i = Checked.Execution.traceWith e sig b i :=
    fun _ hi => h.state (cov.mono (Nat.le_succ_of_le hi))
  have obsEq : ∀ i ≤ j, obsWith e sig b i = Checked.Execution.obsWith e sig b i :=
    fun _ hi => h.obs (cov.mono (Nat.succ_le_succ hi))
  simpa (config := { contextual := true }) (disch := omega) only [eq, obsEq] using rest

theorem publication (h : Match e sig b) (cov : CoveredPrefix e sig b (j+1))
    (src : Tx.publication lm art w (Checked.Execution.traceWith e sig b)
      (Checked.Execution.obsWith e sig b) j p id f) :
    Tx.publication lm art w (traceWith e sig b) (obsWith e sig b) j p id f := by
  have cj := cov.mono (Nat.le_succ j)
  dsimp only [Tx.publication] at src ⊢
  rw [h.state cj,h.publishedCount cj,h.obs cov]
  obtain ⟨a,b',c,d,e',g,i,l,m,n,v⟩ := src
  exact ⟨a,b',c,d,e',g,i,l,m,n,h.validation cov v⟩

theorem destroyCommand (h : Match e sig b) (cov : CoveredPrefix e sig b (j+1)) {index : Nat}
    (src : Tx.destroyCommand lm (Checked.Execution.traceWith e sig b)
      (Checked.Execution.obsWith e sig b) j index) :
    Tx.destroyCommand lm (traceWith e sig b) (obsWith e sig b) j index := by
  dsimp only [Tx.destroyCommand] at src ⊢
  rw [h.state (cov.mono (Nat.le_succ j)),h.obs cov]
  exact src

private theorem liveSq {a c : PlatformState} (src : Checked.Tx.liveSq a c p) :
    Tx.liveSq a c p := by
  obtain ⟨q,i,f,tx,head,sq,destroy,tail,pend,adm,dma,size,unfetched,rest⟩ := src
  refine ⟨q,i,f,tx,head,sq,destroy,tail,pend,adm,dma,size,?_,rest⟩
  rw [Direct.DmaRun.owedTx_eq (by rw [unfetched]; intro bad; contradiction)]
  exact unfetched

theorem owed (h : Match e sig b) (cov : CoveredPrefix e sig b k)
    (src : Checked.Tx.owed lm (Checked.Execution.traceWith e sig b)
      (Checked.Execution.obsWith e sig b) j k p) :
    Tx.owed lm (traceWith e sig b) (obsWith e sig b) j k p := by
  obtain ⟨lt,offline,pub,emit,⟨r,jr,rk,cmd⟩,live⟩ := src
  unfold Tx.owed
  rw [h.state cov,h.state (cov.mono (Nat.le_of_lt lt)),h.publishedCount cov,h.emittedCount cov]
  exact ⟨lt,offline,pub,emit,⟨r,jr,rk,h.destroyCommand (cov.mono rk) cmd⟩,liveSq live⟩

theorem owedDestroyAt (h : Match e sig b) (cov : CoveredPrefix e sig b k)
    {cmd : Ena.DestroyCommand}
    (src : Tx.owedDestroyAt lm (Checked.Execution.traceWith e sig b)
      (Checked.Execution.obsWith e sig b) k cmd) :
    Tx.owedDestroyAt lm (traceWith e sig b) (obsWith e sig b) k cmd := by
  obtain ⟨off,⟨r,rk,d⟩,rest⟩ := src
  dsimp only [Tx.owedDestroyAt]
  rw [h.state cov]
  exact ⟨off,⟨r,rk,h.destroyCommand (cov.mono rk) d⟩,rest⟩

theorem authority (h : Match e sig b) (cov : CoveredPrefix e sig b (k+1))
    (src : Checked.Tx.authority lm art w (Checked.Execution.traceWith e sig b)
      (Checked.Execution.obsWith e sig b) k (Checked.Execution.CoveredPrefix e sig b)) :
    Tx.authority lm art w (traceWith e sig b) (obsWith e sig b) k (CoveredPrefix e sig b) := by
  have ck := cov.mono (Nat.le_succ k)
  constructor
  · intro db
    rw [h.obs cov] at db
    obtain ⟨rank,i,frame,pub,q⟩ := src.1 db
    refine ⟨rank,i,frame,h.publication cov pub,?_⟩
    intro t kt ct count off
    have bt := ct.mono (Nat.le_succ t)
    rw [h.publishedCount bt,h.publishedCount ck] at count
    rw [h.state bt] at off
    rw [h.state ct,h.obs ct,h.state bt]
    exact q t kt (h.covered.mp ct) count off
  · intro sent
    rw [h.obs cov] at sent
    obtain ⟨n,rank,i,frame,nk,pub,count,eq,bytes,user⟩ := src.2 sent
    refine ⟨n,rank,i,frame,nk,h.publication (cov.mono (Nat.succ_le_succ nk)) pub,?_,?_,?_,?_⟩
    · rw [h.emittedCount ck]
      exact count
    · rw [h.obs cov]
      exact eq
    · intro t nt tk
      rw [h.state (ck.mono tk)]
      exact bytes t nt tk
    · rw [h.state ck]
      exact fun u => h.owed ck (user u)

end Match

variable [Kernel.Proofs.NetworkConfig]

theorem Replays.transmit (p : Replays) (src : Checked.TransmitAuthority Kernel.Proofs.selectedKernel) :
    TransmitAuthority Kernel.Proofs.selectedKernel := by
  intro w e sig b hb k cov
  have h : Match e sig b := p.matchRun hb
  exact h.authority cov (src w e sig b hb k (h.covered.mp cov))

end Kernel.Proofs.Refinement
