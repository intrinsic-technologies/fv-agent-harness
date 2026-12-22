import Kernel.Proofs.HighCopyChunks
import Kernel.Proofs.SlotModelService

namespace Kernel.Proofs.Direct.HighCopy
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.PageTable
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Elf
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

def Logged (J : Addr → UInt8 → Prop) (writes : List (Addr × UInt8)) : Prop :=
  ∀ p v, (p,v) ∈ writes → ¬ SlotModel.Workspace p → ¬ NmiFrameBytes awsInterruptProfile p → J p v

variable {J J' : Addr → UInt8 → Prop} {writes : List (Addr × UInt8)}
variable {p va d a : Addr} {v : UInt8} {slot i : Fin 16} {m : Ram}
variable {s : TraceStates} {j k n t : Nat} {stores : Nat → List (Addr × UInt8)}
variable {lm : KernelLinkMap} {art : KernelArtifact} {covered : Nat → Prop}

theorem Logged.direct {e : PlatformEnv} {b : PlatformState} {u : BusCpu} {eff : Effect}
    (h : SlotModel.Issued e b u eff) : Logged J (storesAt e b) := by
  intro q v hit outside _
  rw [h.log] at hit
  exact False.elim (outside (h.allowed.dest hit))

theorem Logged.mono (h : Logged J writes) (f : ∀ q b, J q b → J' q b) : Logged J' writes :=
  fun q b hit wk ist => f q b (h q b hit wk ist)

theorem Logged.in_slot (h : Logged J writes) (hit : (p,v) ∈ writes)
    (inside : (c6iMetalLayout.slotRange i).contains p) : J p v := by
  have low : 47 * 2^30 ≤ p.toNat := Nat.le_trans (c6iMetalLayout_slotBounds i).1 inside.1
  apply h p v hit
  · intro work
    have := work.bounds
    omega
  · rw [InterruptFrame.inside]
    omega

theorem Logged.dma (h : Logged J writes) (hit : (p,v) ∈ writes)
    (inside : HighCert.Dma p) : J p v := by
  unfold HighCert.Dma at inside
  apply h p v hit
  · intro work
    have := work.bounds
    omega
  · rw [InterruptFrame.inside]
    omega

theorem RxLog.slot_eq (log : RxLog m slot va a n p v)
    (inside : (c6iMetalLayout.slotRange i).contains p) : i = slot := by
  obtain ⟨_,_,mapped,_⟩ := log
  have own := userByteAddress_in_slot mapped
  apply Classical.byContradiction
  intro diff
  have separate := c6iMetalLayout_valid.slotsPairwiseDisjoint i slot diff
  unfold PhysRange.disjoint at separate
  unfold PhysRange.contains at own inside
  omega

def rxAt (b : PlatformState) : Addr → UInt8 → Prop :=
  RxLog b.cpu.external 0 (regRsi b.cpu) (regRdx b.cpu) (regRcx b.cpu).toNat

theorem receive_store (tree : SlotMap.Holds (s k).cpu.external 0)
    (log : Logged (fun q b => Transport.service lm s t ∧ rxAt (s k) q b) (stores t))
    (hit : (p,v) ∈ stores t) (inside : (c6iMetalLayout.slotRange i).contains p) :
    i = 0 ∧ Transport.service lm s t ∧ ∃ off < (regRcx (s k).cpu).toNat,
      let addr := (regRsi (s k).cpu).toNat + off
      userByteAddress (s k).cpu.external 0 addr true p ∧
      p.toNat = (c6iMetalLayout.slotBase 0).toNat +
        (if addr < hugeVaBase then addr - USER_VA_BASE else userWindowSize + (addr - hugeVaBase)) ∧
      peek (s k).cpu.external (BitVec.ofNat 64 ((regRdx (s k).cpu).toNat + off)) = some v := by
  obtain ⟨service,byte⟩ := log.in_slot hit inside
  refine ⟨RxLog.slot_eq byte inside,service,?_⟩
  obtain ⟨off,h,mapped,get⟩ := byte
  refine ⟨off,h,mapped,position tree mapped,?_⟩
  rw [BitVec.ofNat_add,BitVec.ofNat_toNat]
  exact get

theorem receiveCopy (req : Transport.request lm art s j k 35)
    (proc : regRdi (s k).cpu = Transport.proc lm 0)
    (dest : regRsi (s k).cpu = regRdi (s j).cpu)
    (len : (regRcx (s k).cpu).toNat ≤ (regRsi (s j).cpu).toNat)
    (bound : (regRdx (s k).cpu).toNat + (regRcx (s k).cpu).toNat ≤ enaRxBufBase + enaRxBufPoolSize)
    (tree : SlotMap.Holds (s k).cpu.external 0)
    (record : ∀ t, k ≤ t → covered (t+1) →
      (∀ r, k ≤ r → r ≤ t → (s r).cpu.CPL = 0 ∧ (regRsp (s r).cpu).toNat ≤ (regRsp (s k).cpu).toNat) →
      Logged (fun p v => Transport.service lm s t ∧ rxAt (s k) p v) (stores t)) :
    Transport.receiveCopy lm art s k stores covered := by
  intro _ _ _ _
  refine ⟨j,req,proc,dest,len,bound,?_⟩
  intro t time cov stack p v hit i inside
  exact receive_store tree (record t time cov stack) hit inside

theorem rx_ioStores (log : Logged (RxLog m slot va a n) writes) :
    Transport.ioStores lm art s k writes := by
  intro p v hit
  have away : ¬ HighCert.Dma p := by
    intro dma
    obtain ⟨_,_,mapped,_⟩ := log.dma hit dma
    have := Nat.le_trans (c6iMetalLayout_slotBounds slot).1 (userByteAddress_in_slot mapped).1
    unfold HighCert.Dma at dma
    omega
  unfold HighCert.Dma at away
  refine ⟨?_,?_,?_⟩
  · change 0x1604000 ≤ p.toNat → p.toNat < 0x1605000 → _
    intro lo hi
    exfalso
    omega
  · change 0x1620000 ≤ p.toNat → p.toNat < 0x1630000 → _
    intro lo hi
    exfalso
    omega
  · change 0x1606000 ≤ p.toNat → p.toNat < 0x1607000 → _
    intro lo hi
    exfalso
    omega

end Kernel.Proofs.Direct.HighCopy
