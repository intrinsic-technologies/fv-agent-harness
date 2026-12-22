import Harness.Proofs.ByteCopy

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Pipes
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout X86Proofs
open _root_.JobChannel.Harness Harness.Spec.Runtime
open Low (Word)
variable {d e : Pipe} {j : Journal} {r : KernelRun} {k n i t : Nat} {m m' : Ram}
  {p a x : Word} {v : BitVec n}
open Low (stage Reached reg lo num stride Ordinary)
variable {root q : Word} {l u : Nat} {b : UInt8} {data : Bytes}

variable {start : Nat}

theorem writeIteration (o : Ordinary r) (h : Reached r k root 0x202890)
    (a : Area (r.state k).cpu.external d)
    (ring : reg (stage r k) 14 = stride d)
    (base : reg (stage r k) 2 = num start)
    (count : reg (stage r k) 3 = num n)
    (idx : reg (stage r k) 6 = num i) (hi : i < n) (cap : n ≤ chunkMax) :
    WriteIteration r k root d i n ((start+i) % chunkMax) := by
  have len := Nat.lt_of_lt_of_le hi cap
  have fit : (start+i) % chunkMax < chunkMax := Nat.mod_lt _ (by decide)
  have rd := (a.stage.scratch len).toBacked
  have get := Low.loadScratch o h (by rw [idx,Low.scratchAt]) rd
  have compute := Low.writeIndex o get.dest
  have reduce := Low.maskIndex o compute.dest
  have addr : reg (stage r (k+3)) 8 = num ((start+i) % chunkMax) := by
    rw [reduce.val,lo,compute.val,get.other 2 (by decide),get.other 6 (by decide),idx,base]
    exact Low.maskedSum start i
  have range := get.still.trans (compute.still.trans reduce.still)
  have place := storeCell o reduce.dest (a.move range.frame)
    (by rw [reduce.other _ (by decide),compute.other _ (by decide),get.other _ (by decide),ring])
    addr fit
  have keep (j : BitVec 5) (a : j ≠ 7) (b : j ≠ 8) :
      reg (stage r (k+4)) j = reg (stage r k) j := by
    rw [place.regs,reduce.other _ b,compute.other _ b,get.other _ a]
  have inc := Low.Loop.advance .send o place.dest hi cap
    ((keep 3 (by decide) (by decide)).trans count)
    ((keep 6 (by decide) (by decide)).trans idx)
  refine ⟨⟨range,?_,place.quiet,inc.range,
    ((Shelter.plain range).trans place.frame.toShelter).trans (.plain inc.range)⟩,inc.dest,inc.val,?_⟩
  · have val : (reg (stage r (k+3)) 7).setWidth 8 =
        (ramReadByte (r.state k).cpu.external (scratch i)).toBitVec := by
      rw [reduce.other _ (by decide),compute.other _ (by decide),get.val,← Low.byteAt rd]
    rw [←val]
    exact place.result
  · exact fun j ne a b => (inc.other j ne).trans (keep j a b)

theorem readIteration (o : Ordinary r) (h : Reached r k root 0x202610)
    (a : Area (r.state k).cpu.external d)
    (ring : reg (stage r k) 13 = stride d)
    (base : reg (stage r k) 0 = num start)
    (count : reg (stage r k) 3 = num n)
    (idx : reg (stage r k) 1 = num i) (hi : i < n) (cap : n ≤ chunkMax) :
    ReadIteration r k root d i n ((start+i) % chunkMax) := by
  have len := Nat.lt_of_lt_of_le hi cap
  have fit : (start+i) % chunkMax < chunkMax := Nat.mod_lt _ (by decide)
  have compute := Low.readIndex o h
  have reduce := Low.maskReadIndex o compute.dest
  have addr : reg (stage r (k+2)) 2 = num ((start+i) % chunkMax) := by
    rw [reduce.val,lo,compute.val,idx,base]
    exact Low.maskedSum start i
  have setup := compute.still.trans reduce.still
  have rd := ((a.move setup.frame).stage.cell fit).toBacked
  have get := Low.loadCell o reduce.dest
    (by rw [reduce.other _ (by decide),compute.other _ (by decide),ring,addr,Low.cellAt]) rd
  have range := setup.trans get.still
  have keep (j : BitVec 5) (b : j ≠ 2) : reg (stage r (k+3)) j = reg (stage r k) j := by
    rw [get.other _ b,reduce.other _ b,compute.other _ b]
  have place := storeScratch o get.dest (a.move range.frame) ((keep 1 (by decide)).trans idx) len
  have inc := Low.Loop.advance .recv o place.dest hi cap
    ((place.regs 3).trans ((keep 3 (by decide)).trans count))
    ((place.regs 1).trans ((keep 1 (by decide)).trans idx))
  refine ⟨⟨range,?_,place.quiet,inc.range,
    ((Shelter.plain range).trans place.frame.toShelter).trans (.plain inc.range)⟩,inc.dest,inc.val,?_⟩
  · have val : (reg (stage r (k+3)) 2).setWidth 8 =
        ((sampleAt r k d).buffer.atIndex ((start+i)%chunkMax)).toBitVec := by
      have atCell : ramReadByte (r.state (k+2)).cpu.external (cell d ((start+i)%chunkMax)) =
          (sampleAt r k d).buffer.atIndex ((start+i)%chunkMax) := setup.frame.cell d fit
      rw [get.val,←atCell,←Low.byteAt rd]
    rw [←val]
    exact place.result
  · exact fun j ne b => (inc.other j ne).trans ((place.regs j).trans (keep j b))

end JobChannel.HTTPS.Agent.Pipes
