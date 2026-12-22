import Kernel.Proofs.PrepMsrDebug
import Kernel.Proofs.PrepRamEncoded
import Kernel.Proofs.PrepNmiBase
import Kernel.Proofs.PrepPlanSafety

namespace Kernel.Proofs.Direct.PrepMsr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

abbrev Registers := Runtime.Array 32 Addr

def operands (i : BitVec 32) (v : Addr) (r : Registers) : Prop :=
  r[1].extractLsb' 0 32 = i ∧
  Runtime.concatBits (leftSize := 32) (rightSize := 32)
    (r[2].extractLsb' 0 32) (r[0].extractLsb' 0 32) = v

inductive Control : Addr → Nat → (Registers → Prop) → (Cpu → Cpu) → Prop where
  | debug : Control 0x2002e8 3 (fun r => r[0] = 0) id
  | msr {pc i v put} : WriteAt pc i v put → Control pc 2 (operands i v) put

namespace Control
variable {pc : Addr} {n : Nat} {guard : Registers → Prop} {put : Cpu → Cpu}
variable {s : GrubBoot.State} {a : Option AsyncSignal}
variable {w : InitialWorld} {l : Loader} {orig : Ram} {e : PlatformEnv} {hw : Hardware}

def out (put : Cpu → Cpu) (n : Nat) (a : Option AsyncSignal) (s : GrubBoot.State) :
    GrubBoot.State :=
  { cpu := put (finishStep (prepared (raiseCpuSignal a s.cpu) n))
    pci := s.pci
    index := s.index+1 }

theorem active (site : Control pc n guard put) (ip : s.cpu.RIP = pc) : terminal s = false := by
  unfold terminal
  rw [ip]
  cases site with
  | debug => decide
  | msr m => cases m <;> decide

theorem inside (site : Control pc n guard put) : inText (pc + BitVec.ofNat 64 n) := by
  unfold inText
  cases site with
  | debug => decide
  | msr m => cases m <;> decide

theorem core (site : Control pc n guard put) {b : Bindings} {x : Cpu}
    (h : PrepRam.Core b x) : PrepRam.Core b (put (finishStep (prepared x n))) := by
  cases site with
  | debug => exact h.transfer_eq rfl rfl
  | msr m =>
    cases m <;> exact
      ⟨⟨⟨h.machine.cr0,h.machine.pat,h.machine.deft,h.machine.fixed,h.machine.base,h.machine.mask⟩,
        h.machine.env,h.machine.cr4,h.machine.nxe,h.machine.lme,h.machine.lma,h.machine.cr3⟩,
        h.cs,h.priv,h.debug,h.seg,h.stack,h.root,h.tables⟩

theorem context (site : Control pc n guard put) (ctx : PrepNmi.Context false s.cpu)
    (a : Option AsyncSignal) : PrepNmi.Context false (out put n a s).cpu := by
  have h := ctx.raise a
  cases site with
  | debug => exact h.transfer rfl (Frame.refl _) (Frame.refl _) h.rsp
  | msr m =>
    cases m <;> exact
      ⟨⟨h.tables.gdtr,h.tables.idtr,h.tables.tr,h.tables.ldtr,h.tables.installed⟩,
        h.backed,h.ss,h.vmx,h.nt,h.vm,h.rsp⟩

theorem preserved (site : Control pc n guard put) (s : GrubBoot.State) (a : Option AsyncSignal) :
    let t := out put n a s
    t.cpu.GPR = s.cpu.GPR ∧ t.cpu.external = s.cpu.external ∧
    t.cpu.CPL = s.cpu.CPL ∧ t.cpu.traceEventsRev = s.cpu.traceEventsRev := by
  have same (x : Cpu) : (put (finishStep (prepared x n))).GPR = x.GPR ∧
      (put (finishStep (prepared x n))).external = x.external ∧
      (put (finishStep (prepared x n))).CPL = x.CPL ∧
      (put (finishStep (prepared x n))).traceEventsRev = x.traceEventsRev := by
    cases site with
    | debug => exact ⟨rfl,rfl,rfl,rfl⟩
    | msr m => cases m <;> exact ⟨rfl,rfl,rfl,rfl⟩
  rcases a with _ | (_ | _) <;> exact same _

theorem next (site : Control pc n guard put) (ip : s.cpu.RIP = pc)
    (quiet : IRQ.Quiet (raiseCpuSignal a s.cpu)) :
    (out put n a s).cpu.RIP = pc + BitVec.ofNat 64 n := by
  have straight (x : Cpu) : (put (finishStep (prepared x n))).RIP =
      (if !false && !x.Repeat_String_Operation && !x.«MSRLIST::In_Process»
       then BitVec.add x.RIP (BitVec.ofNat 64 n) else x.RIP) := by
    cases site with
    | debug => rfl
    | msr m => cases m <;> rfl
  have hip : (raiseCpuSignal a s.cpu).RIP = pc := by rcases a with _ | (_ | _) <;> exact ip
  change (put (finishStep (prepared (raiseCpuSignal a s.cpu) n))).RIP = _
  rw [straight,quiet.repeatClear,quiet.msr,hip]
  rfl

variable [Kernel.Proofs.NetworkConfig]

theorem safe (site : Control pc n guard put) (ip : s.cpu.RIP = pc)
    (quiet : IRQ.Quiet (raiseCpuSignal a s.cpu)) (hs : PrepPlan.Safe w l orig s) :
    PrepPlan.Safe w l orig (out put n a s) := by
  obtain ⟨_,mem,cpl,_⟩ := site.preserved s a
  exact ⟨cpl.trans hs.ring,site.next ip quiet ▸ site.inside,mem.symm ▸ hs.ram⟩

theorem move (site : Control pc n guard put) (a : Option AsyncSignal)
    (ip : s.cpu.RIP = pc) (args : guard s.cpu.GPR)
    (fs : s.cpu.FS = mkNullSeg true) (gs : s.cpu.GS = mkNullSeg true)
    (ctx : PrepNmi.Context false s.cpu)
    (ready : letI := GrubBoot.bindings e hw s.pci s.index
             IRQ.Armed (raiseCpuSignal a s.cpu))
    (code : Immutable s.cpu.external) :
    PrepPlan.Move e hw a s (out put n a s) := by
  letI := GrubBoot.bindings e hw s.pci s.index
  let x := raiseCpuSignal a s.cpu
  have h : IRQ.Armed x := ready
  have c : PrepRam.Core (GrubBoot.bindings e hw s.pci s.index) x := h.model
  have vmx := (ctx.raise a).vmx
  have hip : x.RIP = pc := by rcases a with _ | (_ | _) <;> exact ip
  have im : Immutable x.external := by rcases a with _ | (_ | _) <;> exact code
  have fetch {bs} (enc : Encoded pc bs) : BytesAt x x.RIP bs :=
    PrepRam.encodedAt im (hip.symm ▸ enc)
  have gx : guard x.GPR := by rcases a with _ | (_ | _) <;> exact args
  have log : NoPort s.cpu.traceEventsRev (out put n a s).cpu.traceEventsRev := by
    rw [(site.preserved s a).2.2.2]
    exact .same
  apply PrepPlan.Move.noPort (site.active ip) _ log.empty.1 log.empty.2
  change X86.Machine.step x = some (.next (put (finishStep (prepared x n))))
  cases site with
  | debug =>
    exact dr7_step c.machine.env x h c.priv vmx c.debug c.machine.cr4 gx
      (fetch dr7_encoded) (by change x.RIP.toNat + 3 ≤ 2^30; rw [hip]; decide)
  | msr m =>
    have hooks := m.hooks e hw s.pci s.index (prepared x 2)
      (by rcases a with _ | (_ | _) <;> exact fs) (by rcases a with _ | (_ | _) <;> exact gs)
    have step := wrmsr_step m x h c.priv vmx gx.1 gx.2 hooks
      (fetch m.encoded) (by change x.RIP.toNat + 2 ≤ 2^30; rw [hip]; cases m <;> decide)
    cases m <;> exact step

end Control

end Kernel.Proofs.Direct.PrepMsr
