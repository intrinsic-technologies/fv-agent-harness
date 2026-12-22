import Kernel.Proofs.FamilyVmRxCopyHistory

namespace Kernel.Proofs.Direct.RunIngress.RxCopy
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open Direct.SlotModel.StackOnly.HighCert (RxWindow rxCount_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {e : PlatformEnv} {sig : SignalSchedule} {b x y z : PlatformState}
  {k h h' r j v u0 s0 : Nat} {o : StepObs} {live live' S : List RxCompletion}
  {c pkt : RxCompletion} {cap : Addr} {f : ByteArray} {t : BusCpu}

theorem field2_same {m : Ram} {a w w' : Nat} (hf : RunService.Field m a 2 w)
    (hf' : RunService.Field m a 2 w') (hw : w < 65536) (hw' : w' < 65536) : w = w' := by
  have u := hf.u16.symm.trans hf'.u16
  have n := congrArg UInt16.toNat u
  first
    | (simp only [Nat.toUInt16_eq] at n; omega)
    | (simp at n; omega)

theorem field1_same {m : Ram} {a w w' : Nat} (hf : RunService.Field m a 1 w)
    (hf' : RunService.Field m a 1 w') (hw : w < 256) (hw' : w' < 256) : w = w' := by
  have u := (hf 0 (by decide)).symm.trans (hf' 0 (by decide))
  have n := congrArg UInt8.toNat (Option.some.inj u)
  first
    | (simp [Service.Shadow.octets] at n; omega)
    | (simp [Service.octets] at n; omega)
    | (simp at n; omega)

theorem rxDeliveredDevice {h0 : Nat} {x0 : PlatformState} {live0 : List RxCompletion}
    (start : RunService.Running e sig b s0 h0 live0 x0)
    (seed : RunService.produced e sig b (s0 - 1) ≤ pkt.producer)
    (seedArrived : ∀ c ∈ live0 ++ RunService.waiting x0.nic.dev,
      RunService.produced e sig b (s0 - 1) ≤ c.producer → Arrived e sig b (s0 - 1) c)
    (path : Span e sig (RingTick e sig b) s0 x0 u0 (traceWith e sig b u0))
    (cov : CoveredPrefix e sig b u0)
    (head : RunService.Reading e sig b h pkt live u0 (traceWith e sig b u0))
    (ends : RunService.Ends pkt)
    (bytes : RunService.Payload (traceWith e sig b u0).cpu.external pkt.id
      pkt.metadata.offset.toNat f)
    (len : f.size = pkt.len) :
    RxDeliveredAt e sig b u0 pkt cap f := by
  obtain ⟨tail,runH⟩ := head
  change RunService.Running e sig b u0 h (pkt :: (live ++ tail)) (traceWith e sig b u0) at runH
  obtain ⟨desc,packet⟩ := runH.ring.current
  obtain ⟨f',len',bytes',src⟩ := packet.data
  have same : f' = f := payloadSame bytes' bytes (len'.trans len.symm)
  subst same
  obtain ⟨j,ju,frame,lo,hi⟩ := src ends
  have arrive : pkt.producer < RunService.produced e sig b (j+1) := hi (j+1) (Nat.lt_succ_self _) ju
  have s0j : s0 ≤ j + 1 := by
    rcases Nat.lt_or_ge (j+1) s0 with lt | ge
    · have := hi (s0 - 1) (by omega) (by have := span_le path; omega)
      omega
    · exact ge
  have base : HoldJ e sig b pkt.producer j s0 x0 := by
    refine ⟨h0,live0,start,fun hj hr => ?_⟩
    have jeq : j + 1 = s0 := by omega
    have cnt := start.ring.count
    have fr := start.toScheduled.count
    have atS : traceWith e sig b s0 = x0 := start.actual
    have arr := arrive
    rw [jeq] at arr
    obtain ⟨c,mem,prod⟩ := ordered_rank start.ring.ranks hr (by omega)
    have jm : j = s0 - 1 := by omega
    refine ⟨c,mem,prod,⟨?_,?_⟩,?_⟩
    · intro u lo hi'
      have : u = s0 := by omega
      rw [this,atS]
      unfold RxBufferPosted
      rw [start.ring.no_reuse mem]
      exact Bool.false_ne_true
    · intro u lo hi'
      omega
    · rw [jm]
      exact seedArrived c mem (by omega)
  obtain ⟨hc,Lc,runC,wit⟩ := HoldJ.span path base lo arrive
  obtain ⟨eqh,count⟩ := running_same runC runH
  have rank : pkt.producer = h := runH.ring.rank
  obtain ⟨c,mem,prod,free,arr⟩ := wit ju (by omega)
  cases Lc with
  | nil => simp at count
  | cons c0 rest =>
    have o := runC.ring.ranks
    rw [List.cons_append] at o mem
    have isHead : c = c0 := ordered_head o mem (by omega)
    subst isHead
    have r0 : c.producer = h := by omega
    have d0 := runC.ring.entries c List.mem_cons_self
    rw [r0] at d0
    have pc := runC.ring.packets c (List.mem_append_left _ List.mem_cons_self)
    have ids := descriptor_same d0 desc pc.small packet.small
    have lens := field2_same d0.length desc.length (by have := pc.fits; omega)
      (by have := packet.fits; omega)
    have offs := field1_same d0.offset desc.offset
      (by first | exact UInt8.toNat_lt _ | exact UInt8.toNat_lt_size _ | omega)
      (by first | exact UInt8.toNat_lt _ | exact UInt8.toNat_lt_size _ | omega)
    rw [ids] at free
    obtain ⟨x',t',ex,xs,bus',obs',wa⟩ := arr
    have entry (i : Nat) (hi : i < pkt.len) : ∃ pos value,
        (⟨.payload pos pkt.id, BitVec.ofNat 64 (RunService.bufBase pkt.id +
          pkt.metadata.offset.toNat + i), value⟩ : DmaWrite) ∈
        (RxPost.asyncStep e (raiseSignal (sig j) x') t').journal := by
      obtain ⟨pos,value,m'⟩ := wa i (by rw [lens]; exact hi)
      rw [ids,offs] at m'
      exact ⟨pos,value,m'⟩
    obtain ⟨pos0,v0,m0⟩ := entry 0 packet.nonempty
    obtain ⟨f'',arrF,frames⟩ := RxPost.payload_step m0 rfl
    have xsr : (raiseSignal (sig j) x').stepNum = j := ((raised_fields (sig j) x').2.2.1).trans xs
    rw [xsr,frame] at arrF
    obtain rfl := Option.some.inj arrF
    have fmem : f' ∈ (obsWith e sig b j).rxFrames := by
      rw [obs',frames]
      exact List.mem_singleton_self _
    refine ⟨cov,fun p hp => ?_⟩
    have addr := packet.address
    simp only [RxWindow,Window] at hp
    have pl := p.isLt
    rw [rxCount_nat] at hp
    obtain ⟨pos,value,m'⟩ := entry (p.toNat - (RunService.source pkt).toNat) (by omega)
    have pe : BitVec.ofNat 64 (RunService.bufBase pkt.id + pkt.metadata.offset.toNat +
        (p.toNat - (RunService.source pkt).toNat)) = p := by
      apply BitVec.eq_of_toNat_eq
      rw [addr_nat (by omega)]
      omega
    rw [pe] at m'
    have mobs : (⟨.payload pos pkt.id, p, value⟩ : DmaWrite) ∈ (obsWith e sig b j).deviceJournal := by
      rw [obs',RxPost.journal_split]
      exact List.mem_append_right _ m'
    exact ⟨⟨j,pos,pkt.id,value⟩,rfl,fmem,ju,⟨rfl,⟨_,fmem,rfl⟩,mobs⟩,free.1,free.2⟩

theorem rxDeliveredDeviceFrom (ring : RingFromJ e sig b u0 (traceWith e sig b u0))
    (cov : CoveredPrefix e sig b u0)
    (head : RunService.Reading e sig b h pkt live u0 (traceWith e sig b u0))
    (ends : RunService.Ends pkt)
    (bytes : RunService.Payload (traceWith e sig b u0).cpu.external pkt.id
      pkt.metadata.offset.toNat f)
    (len : f.size = pkt.len) :
    RxDeliveredAt e sig b u0 pkt cap f := by
  obtain ⟨s0,x0,h0,live0,start,zero,arr,path⟩ := ring
  exact rxDeliveredDevice start (by rw [zero]; exact Nat.zero_le _) (fun c hc _ => arr c hc) path
    cov head ends bytes len

end Kernel.Proofs.Direct.RunIngress.RxCopy
