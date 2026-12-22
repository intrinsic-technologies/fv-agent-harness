import Kernel.Proofs.LoaderSpanMemory
import Kernel.Proofs.Checked.Tx
import Kernel.Spec.Guarantees.Transport
import X86Proofs.Core.BvKernel.Tactic

namespace Kernel.Proofs.Direct.NetRun

open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.PageTable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {lm : KernelLinkMap} {a : KernelArtifact} {w : InitialWorld}
  {s : TraceStates} {o : TraceEvents} {j k n p id : Nat} {f : ByteArray}
  {covered : Nat → Prop}

theorem low16 (m : Ram) (d : Addr) :
    (ramReadU16 m d).toNat = (ramReadU32 m d).toNat % 65536 := by
  have h : (ramReadU16 m d).toBitVec = (ramReadU32 m d).toBitVec.setWidth 16 := by
    unfold ramReadU16 ramReadU32
    simp only [UInt16.toBitVec_or, UInt16.toBitVec_shiftLeft, UInt8.toBitVec_toUInt16,
      UInt16.toBitVec_ofNat, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
      UInt8.toBitVec_toUInt32, UInt32.toBitVec_ofNat]
    bv_kernel
  change (ramReadU16 m d).toBitVec.toNat = _
  rw [h, BitVec.toNat_setWidth]
  rfl

theorem submitted_eq (pub : Tx.publication lm a w s o k p id f) :
    Transport.submitted (s k) ((p + 1) % 65536) = f := by
  obtain ⟨_,_,_,_,_,rfl,size,ctrl,_,addr,_,call,verdict,fs,bs,lt,charge,
    _,_,_,_,_,_,_,_,valid⟩ := pub
  have le : call ≤ k := by
    have h₁ := charge.1
    have h₂ := charge.2.1
    have h₃ := charge.2.2.1
    omega
  have bytes := (valid k le (Nat.le_refl _)).2.2
  unfold Transport.submitted
  dsimp only
  rw [Tx.descriptorAtTail_succ_rank,addr,low16,ctrl]
  have len : (0x1c000000 + (1 - p / 256 % 2) * 2 ^ 24 + f.size) % 65536 = f.size := by
    omega
  rw [len]
  have fits : (Tx.bufferAddr 0).toNat + f.size ≤ 2 ^ 64 := by
    change 0x1620000 + f.size ≤ 2 ^ 64
    omega
  exact (LoaderSpan.Contents.of_bytes fits (m := (s k).cpu.external)
    (fun i hi => bytes ⟨i,hi⟩)).read

theorem charged (pub : Tx.publication lm a w s o k p id f)
    (req : Transport.request lm a s j k 34) :
    Tx.TxChargeWindow lm s j k f.size := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,call,verdict,fs,bs,lt,charge,
    _,_,_,_,_,_,_,_,valid⟩ := pub
  have before : j < call := by
    apply Nat.lt_of_not_ge
    intro le
    have kernel := (valid j le (Nat.le_of_lt req.1)).1.1
    rw [req.2.1.1] at kernel
    contradiction
  exact ⟨fs,bs,Nat.lt_trans before (Nat.lt_trans lt charge.1),charge.2⟩

theorem publication (pub : Tx.publication lm a w s o k p id f)
    (req : Transport.request lm a s j k 34) (len : (regRsi (s j).cpu).toNat = f.size)
    (quiet : ∀ t, j ≤ t → t < k → Tx.txDoorbellWrites (o t) = [])
    (source : ∀ i : Fin f.size,
      userMappedByte (s j).cpu.external ((regRdi (s j).cpu).toNat + i.val) f[i.val])
    (e : Ena.MmioWriteEvent) (he : e ∈ Tx.txDoorbellWrites (o k)) :
    Transport.publication lm a w s o k e := by
  have frame := submitted_eq pub
  have paid := charged pub req
  obtain ⟨_,_,_,rank,door,rfl,_,ctrl,metadata,addr,valid⟩ := pub
  rw [door,List.mem_singleton] at he
  subst e
  have wrap : ((p + 1) % 65536).toUInt32.toNat = (p + 1) % 65536 := by
    change ((p + 1) % 65536) % 4294967296 = _
    omega
  unfold Transport.publication
  dsimp only
  have zero : (0 * 2 ^ 22) / 2 ^ 22 = 0 := by rw [Nat.zero_mul,Nat.zero_div]
  have frame' : Transport.submitted (s k) ((p + 1) % 65536).toUInt32.toNat = f :=
    (congrArg (Transport.submitted (s k)) wrap).trans frame
  have source' : ∀ i : Fin (Transport.submitted (s k) ((p + 1) % 65536).toUInt32.toNat).size,
      userMappedByte (s j).cpu.external ((regRdi (s j).cpu).toNat + i.val)
        (Transport.submitted (s k) ((p + 1) % 65536).toUInt32.toNat)[i.val] := by
    exact Eq.rec (motive := fun g _ => ∀ i : Fin g.size,
      userMappedByte (s j).cpu.external ((regRdi (s j).cpu).toNat + i.val) g[i.val])
      source frame'.symm
  simp only [wrap,frame] at source'
  simp only [wrap,frame,Tx.descriptorAtTail_succ_rank,← rank,metadata,zero]
  exact ⟨door,trivial,trivial,trivial,addr,ctrl,valid.1,j,req,len,quiet,paid,source'⟩

private def published (s : TraceStates) (o : TraceEvents) (k : Nat) : List ByteArray :=
  (Tx.txDoorbellWrites (o k)).map fun e => Transport.submitted (s k) e.value.toNat

private theorem published_at (pub : Tx.publication lm a w s o k p id f) :
    published s o k = [f] := by
  have door := pub.2.2.2.2.1
  have wrap : ((p + 1) % 65536).toUInt32.toNat = (p + 1) % 65536 := by
    change ((p + 1) % 65536) % 4294967296 = _
    omega
  unfold published
  rw [door,List.map_cons,List.map_nil]
  dsimp only
  rw [wrap,submitted_eq pub]

private theorem events_succ {α : Type} (g : Nat → List α) (i : Nat) :
    prefixEvents g (i+1) = prefixEvents g i ++ g i := by
  simp [prefixEvents,List.range_succ]

private theorem count (s : TraceStates) (o : TraceEvents) (i : Nat) :
    (prefixEvents (published s o) i).length = Tx.publishedCount o i := by
  unfold Tx.publishedCount prefixEventCount
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [events_succ,events_succ,List.length_append,List.length_append,ih,published,
      List.length_map]

private theorem extend (g : Nat → List ByteArray) (le : j ≤ k) :
    ∃ rest, prefixEvents g k = prefixEvents g j ++ rest := by
  induction k with
  | zero =>
    have eq : j = 0 := by omega
    subst j
    exact ⟨[],rfl⟩
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le le with lt | rfl
    · obtain ⟨tail,eq⟩ := ih (Nat.le_of_lt_succ lt)
      exact ⟨tail ++ g k,by rw [events_succ,eq,List.append_assoc]⟩
    · exact ⟨[],(List.append_nil _).symm⟩

private theorem same_length_prefix {xs ys r t : List ByteArray}
    (h : xs ++ r = ys ++ t) (len : xs.length = ys.length) : xs = ys := by
  have ht := congrArg (List.take xs.length) h
  rw [List.take_left,len,List.take_left] at ht
  exact ht

theorem emissions (auth : ∀ k < n, Kernel.Proofs.Checked.Tx.authority lm a w s o k covered) :
    Transport.emissions s o n := by
  change (prefixEvents (fun k => (o k).txFrames) n).IsPrefix (prefixEvents (published s o) n)
  induction n with
  | zero => exact ⟨[],rfl⟩
  | succ k ih =>
    obtain ⟨rest,eq⟩ := ih (fun i hi => auth i (by omega))
    have prev : prefixEvents (fun i => (o i).txFrames) k ++ (rest ++ published s o k) =
        prefixEvents (published s o) (k+1) := by
      rw [events_succ,← List.append_assoc,eq]
    rw [events_succ]
    by_cases empty : (o k).txFrames = []
    · rw [empty,List.append_nil]
      exact ⟨_,prev⟩
    obtain ⟨j,p,id,f,le,pub,rank,sent,_⟩ := (auth k (Nat.lt_succ_self _)).2 empty
    obtain ⟨tail,after⟩ := extend (published s o) (Nat.succ_le_succ le)
    rw [events_succ (published s o) j,published_at pub,List.append_assoc] at after
    have len : (prefixEvents (fun i => (o i).txFrames) k).length =
        (prefixEvents (published s o) j).length := by
      rw [count,← pub.2.2.2.1,rank]
      rfl
    have align := same_length_prefix (prev.trans after) len
    rw [sent,align]
    exact ⟨tail,by rw [List.append_assoc,← after]⟩

end Kernel.Proofs.Direct.NetRun
