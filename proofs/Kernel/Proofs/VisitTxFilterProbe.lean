import Kernel.Proofs.VisitTxFilterBranch
import Kernel.Proofs.UserAllocRunCompare
import Kernel.Proofs.EgressRunMacLoop
import Kernel.Proofs.VisitTxFilterSites

namespace Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Direct.IngressFilter (Low)
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem Kernel.Proofs.Direct.SlotModel.LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {x : View} {f : ByteArray} {n : Nat}
  {Q : View → Prop} {pc p : Addr}

def probe (p : Addr) (d : BitVec 8) (v : BitVec 8) : Form :=
  let op := Direct.Form.cmpMem8Imm8 (.base 6 (.d8 d)) v
  {op with guard := fun x => Low x.ram (x.regs[6] + d.signExtend 64) p 1}

theorem probe_ok (p : Addr) (d v : BitVec 8) : HighCert.Verified (probe p d v) := by
  intro _ tick _ s h _ hc g
  have low : Low s.external.ram ((project s).regs[6] + d.signExtend 64) p 1 := g
  refine ⟨trivial,SlotModel.Form.MemCmpRun.bus
    (c := Direct.Form.memCmpByte [] (.base 6 (.d8 d)) v)
    (Direct.Form.cmpMem8Imm8_run (.base 6 (.d8 d)) v
      ⟨by decide,fun _ => by decide⟩ rfl rfl)
    h.toCpuInput hc ?_ (sampleAt s (probe p d v).bytes.length tick)⟩
  rw [show (project s).ea (Direct.Form.memCmpByte [] (.base 6 (.d8 d)) v).am
      (Direct.Form.memCmpByte [] (.base 6 (.d8 d)) v).bytes.length = p from low.eq]
  simp only [Direct.Form.memCmpByte,show (8 : Nat) / 8 = 1 by decide]
  exact ⟨low.bounds.1,low.bounds.2.1,low.present⟩

theorem probe_local (d v : BitVec 8) (stable : ∀ j < 1, Direct.HighCert.Dma (p + bump j) →
    Payload (p + bump j)) : Direct.HighCert.Local Payload (probe p d v) := by
  apply Direct.HighCert.Form.local_of_mem
  intro x m fr g
  change Low x.ram (x.regs[6] + d.signExtend 64) p 1 at g
  have other := g.read.transfer (fun _ => id) stable fr
  refine ⟨⟨g.eq,g.bounds,other.present⟩,fun q => ?_⟩
  change Effect.mk _ x.regs
    ((cmpSpec (memLoad m (x.regs[6] + d.signExtend 64) 8) (v.signExtend 8)).store x.flags) .none = _
  rw [g.eq,Direct.HighCert.Region.load (n := 8) g.read stable fr,← g.eq]
  rfl

theorem probe_present (p : Addr) (d v : BitVec 8) :
    Direct.HighCert.LocalPresent (probe p d v) := by
  intro x m fr g
  change Low x.ram (x.regs[6] + d.signExtend 64) p 1 at g
  have other := g.read.replay (fun _ => id) fr
  refine ⟨⟨g.eq,g.bounds,other.present⟩,fun q => ?_⟩
  change Effect.mk _ x.regs
    ((cmpSpec (memLoad m (x.regs[6] + d.signExtend 64) 8) (v.signExtend 8)).store x.flags) .none = _
  rw [g.eq,Direct.HighCert.Region.value (n := 8) g.read fr,← g.eq]
  rfl

theorem probe_public (p : Addr) (d v : BitVec 8) : Direct.HighCert.Public w (probe p d v) := by
  intro hw x m fr g
  change Low x.ram (x.regs[6] + d.signExtend 64) p 1 at g
  refine ⟨⟨g.eq,g.bounds,fun j hj => ?_⟩,fun _ => ?_⟩
  · rw [fr _ (g.outsideKey hw j hj)]
    exact g.present j hj
  · have rd : memLoad m p 8 = memLoad x.ram p 8 :=
      memLoad_congr fun j hj => congrArg (fun u : Option UInt8 => u.getD 0)
        (fr _ (g.outsideKey hw j hj))
    change Effect.mk _ x.regs
      ((cmpSpec (memLoad m (x.regs[6] + d.signExtend 64) 8) (v.signExtend 8)).store x.flags) .none = _
    rw [g.eq,rd,← g.eq]
    rfl

theorem compare8 (h : Packet x.ram f) (ip : x.pc = pc) (skip : pc ≠ 0x205b90 ∧ pc ≠ 0x202310)
    (i : Nat) (hi : i < f.size) (d v : BitVec 8) (disp : d.signExtend 64 = bump i)
    (bytes : Encoded pc (probe (buf+bump i) d v).bytes) (si : x.regs[6] = buf)
    (cont : Run w n ⟨pc+4,x.regs,(cmpSpec (octet f i) v).store x.flags,x.ram⟩ Q) :
    Run w (n+1) x Q := by
  have src := h.source.sub i 1 hi
  have site : HighCert.Site Payload pc (probe (buf+bump i) d v) :=
    ⟨probe_ok _ _ _,probe_local _ _ src.stable,bytes,by intro s t; rfl,probe_present _ _ _⟩
  have ea : x.regs[6] + d.signExtend 64 = buf + bump i := by rw [si,disp]
  refine readOnly site ⟨skip.1,skip.2,rfl⟩ (probe_public _ _ _) ip
    ⟨ea,src.low.bounds,src.low.present⟩ (fun _ => rfl) fun _ => ?_
  change Run w n ⟨x.pc+4,x.regs,
    (cmpSpec (memLoad x.ram (x.regs[6] + d.signExtend 64) 8) (v.signExtend 8)).store x.flags,x.ram⟩ Q
  rw [ip,ea,h.load hi,BitVec.signExtend_eq]
  exact cont

theorem version {f : ByteArray} (ip : x.pc = 0x2065cd) (arg : Arguments f x) :
    Run w 2 x (fun y =>
      y.pc = (if PacketFilter.byteAt f 14 = 0x45 then 0x2065d7 else 0x2066e8) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  have := arg.lo
  refine compare8 arg.packet ip (by decide) 14 (by omega) 14 0x45 (by decide +kernel)
    (by decide +kernel) arg.si ?_
  refine jcc32 ip2065d1 0x2066e8 0x2065d7 (by decide +kernel) rfl (by decide) (by decide) rfl
    (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,neq_branch,octet]
  have eq : ((PacketFilter.byteAt f 14).toBitVec == 0x45) = true ↔
      PacketFilter.byteAt f 14 = 0x45 := by rw [beq_iff_eq,← UInt8.toBitVec_inj]; rfl
  by_cases h : PacketFilter.byteAt f 14 = 0x45
  · rw [ite_eq_left h,eq.mpr h]; rfl
  · rw [ite_eq_right h,Bool.eq_false_iff.mpr (mt eq.mp h)]; rfl

end Kernel.Proofs.Direct.SlotModel.EgressRun.Filter.VisitTx
