import Kernel.Proofs.EgressRunChargeStores
import Kernel.Proofs.EgressRunIndex
import Kernel.Proofs.PrepMapRead

namespace Kernel.Proofs.Direct.SlotModel.EgressRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

abbrev frameCount := Tx.txFramesCounterVal KernelLinkMap.pinned
abbrev byteCount := Tx.txBytesCounterVal KernelLinkMap.pinned

def Paid (s : TraceStates) (lo hi len : Nat) : Prop :=
  ∃ f u, Tx.TxChargeAt KernelLinkMap.pinned s lo hi f u len ∧
    frameCount (s hi) = frameCount (s (f+1)) ∧ byteCount (s hi) = byteCount (s (u+1))

variable {x y : View} {s : TraceStates} {lo hi f u len : Nat} {b : PlatformState}

theorem frame_count (mt : Matches x (view b)) :
    frameCount b = (frames x.ram).toNat := by
  change (ramReadU64 b.cpu.external 0x62a988).toNat = _
  have h : memLoad b.cpu.external 0x62a988 64 = frames x.ram :=
    mt.mem.load (a := 0x62a988) (n := 64) (by direct_bounds)
  rw [← Direct.PrepMap.load64 _ (by decide),h]

theorem byte_count (mt : Matches x (view b)) :
    byteCount b = (bytes x.ram).toNat := by
  change (ramReadU64 b.cpu.external 0x62a990).toNat = _
  have h : memLoad b.cpu.external 0x62a990 64 = bytes x.ram :=
    mt.mem.load (a := 0x62a990) (n := 64) (by direct_bounds)
  rw [← Direct.PrepMap.load64 _ (by decide),h]

theorem counts_of_frame {m : Ram} (h : Frame Inputs m b.cpu.external) :
    frameCount b = (frames m).toNat ∧ byteCount b = (bytes m).toNat := by
  have hf := h.load (a := 0x62a988) (n := 64) (by direct_bounds)
  have hb := h.load (a := 0x62a990) (n := 64) (by direct_bounds)
  change (ramReadU64 b.cpu.external 0x62a988).toNat = _ ∧
    (ramReadU64 b.cpu.external 0x62a990).toNat = _
  exact ⟨congrArg BitVec.toNat ((Direct.PrepMap.load64 (a := 0x62a988) b.cpu.external (by decide)).symm.trans hf),
    congrArg BitVec.toNat ((Direct.PrepMap.load64 (a := 0x62a990) b.cpu.external (by decide)).symm.trans hb)⟩

theorem Paid.extend {start stop : Nat} (h : Paid s lo hi len)
    (hl : start ≤ lo) (hh : hi ≤ stop)
    (fr : frameCount (s stop) = frameCount (s hi))
    (byts : byteCount (s stop) = byteCount (s hi)) : Paid s start stop len := by
  obtain ⟨p,q,⟨a,b,c,d,e,g,k,l,m,t,r⟩,hf,hb⟩ := h
  exact ⟨p,q,⟨Nat.lt_of_le_of_lt hl a,b,Nat.lt_of_lt_of_le c hh,d,e,g,k,l,m,
    Nat.le_trans (Nat.le_of_eq fr) t,Nat.le_trans (Nat.le_of_eq byts) r⟩,fr.trans hf,byts.trans hb⟩

theorem Paid.ofIssues (h : Tested x y) (go : denied x = false)
    (first : IssueAt s f (incFrame y) (putFrame (incFrame y)))
    (second : IssueAt s u (addBytes (putFrame (incFrame y)))
      (putBytes (addBytes (putFrame (incFrame y)))))
    (lt : lo < f) (order : f < u) (endLt : u < hi)
    (endMem : Frame Inputs (charged x) (s hi).cpu.external) :
    Paid s lo hi x.regs[7].toNat := by
  obtain ⟨a,_,last⟩ := store_values h
  have ff := frame_count first.before
  have fa := frame_count first.after
  have bf := byte_count second.before
  have ba := byte_count second.after
  change frameCount (s f) = (frames y.ram).toNat at ff
  rw [h.ram] at ff
  change frameCount (s (f+1)) =
    (memLoad (memStore y.ram 0x62a988 (incFrame y).regs[2]) 0x62a988 64).toNat at fa
  rw [word64_at,a] at fa
  change byteCount (s u) =
    (memLoad (memStore y.ram 0x62a988 (incFrame y).regs[2]) 0x62a990 64).toNat at bf
  rw [read_past _ _ _ _ _ (by decide),h.ram] at bf
  rw [last] at ba
  obtain ⟨finalF,finalB⟩ := counts_of_frame endMem
  obtain ⟨inc,_,_,_⟩ := accepted go
  obtain ⟨sumF,sumB,limF,limB⟩ := charged_counts go
  have stepF : frameCount (s (f+1)) = frameCount (s f) + 1 :=
    (fa.trans inc).trans (congrArg (· + 1) ff.symm)
  have stepB : byteCount (s (u+1)) = byteCount (s u) + x.regs[7].toNat := by
    change byteCount (s u) = (bytes x.ram).toNat at bf
    exact (ba.trans sumB).trans (congrArg (· + x.regs[7].toNat) bf.symm)
  refine ⟨f,u,⟨lt,order,endLt,first.priv,first.before.pc,second.priv,second.before.pc,stepF,stepB,
    Nat.le_trans (Nat.le_of_eq finalF) limF,Nat.le_trans (Nat.le_of_eq finalB) limB⟩,?_,finalB.trans ba.symm⟩
  exact (finalF.trans sumF).trans (fa.trans inc).symm

end Kernel.Proofs.Direct.SlotModel.EgressRun
