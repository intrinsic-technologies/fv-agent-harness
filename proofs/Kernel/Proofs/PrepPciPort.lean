import Kernel.Proofs.PrepPciPreserve
import Kernel.Proofs.PrepPciBars
import Kernel.Proofs.PortCodecSites
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.PrepPci
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.GrubBoot
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

inductive Port where
  | input
  | output (port : UInt16) (value : UInt32)
  | enable

namespace Port

def ip : Port → Addr
  | .input => 0x2074ea
  | .output _ _ => 0x2074d9
  | .enable => 0x2074d2

def next : Port → Addr
  | .input => 0x2074eb
  | .output _ _ => 0x2074da
  | .enable => 0x2074d4

def Args : Port → Regs → Prop
  | .input, rs => rs[2].setWidth 16 = 0xcfc
  | .output p v, rs => rs[2].setWidth 16 = p.toBitVec ∧ rs[0].setWidth 32 = v.toBitVec
  | .enable, rs => rs[2].setWidth 16 = 0xcfc ∧ rs[0].setWidth 16 = 6

def Allowed (h : Hardware) (p r : Pci) : Port → Prop
  | .input => p.selected = true ∧ r = p
  | .output port v => transaction h p [] [⟨port,4,v⟩] = some r
  | .enable => p = commandState 0 ∧ r = commandState 6

def result (h : Hardware) (p : Pci) (rs : Regs) : Port → Regs
  | .input => Vector.set rs 0 ((p.read h).toBitVec.setWidth 64)
  | .output .. | .enable => rs

structure Retired (op : Port) (h : Hardware) (r : Pci) (a : Option AsyncSignal)
    (s t : GrubBoot.State) : Prop where
  pc : t.cpu.RIP = op.next
  pci : t.pci = r
  regs : t.cpu.GPR = op.result h s.pci s.cpu.GPR
  flags : t.cpu.RFLAGS = s.cpu.RFLAGS
  ram : t.cpu.external = s.cpu.external
  fixed : fixedPart t.cpu = fixedPart (raiseCpuSignal a s.cpu)
  book : ∃ n log, residue t.cpu = {record n .pure (fun _ => false)
    {raiseCpuSignal a s.cpu with external := ()} with traceEventsRev := log}

variable {h : Hardware} {e : PlatformEnv} {r : Pci} {op : Port} {s t : GrubBoot.State}
variable {a : Option AsyncSignal}

theorem active (pc : s.cpu.RIP = op.ip) : terminal s = false := by
  unfold terminal
  rw [pc]
  cases op <;> simp only [ip] <;> decide

variable [Kernel.Proofs.NetworkConfig]

theorem Retired.maintain {w : InitialWorld} {l : Loader} {m : Ram}
    (out : op.Retired h r a s t) (before : Maintained w l m s) : Maintained w l m t := by
  obtain ⟨n,log,book⟩ := out.book
  refine before.port out.fixed ?_ (out.ram.trans (raised_ram a s.cpu).symm) book ?_
  · rw [out.pc]
    cases op <;> simp only [next,inText] <;> decide
  · rw [out.regs,raised_regs]
    cases op with
    | input => exact .inr ⟨_,rfl⟩
    | output | enable => exact .inl rfl

theorem move (op : Port) (e : PlatformEnv) (a : Option AsyncSignal)
    (pc : s.cpu.RIP = op.ip) (args : op.Args s.cpu.GPR)
    (ok : op.Allowed h s.pci r) :
    letI := bindings e h s.pci s.index
    IRQ.Armed (raiseCpuSignal a s.cpu) → Immutable (raiseCpuSignal a s.cpu).external →
      (raiseCpuSignal a s.cpu).VMX_Operation_Mode = .Outside_VMX_Operation →
      ∃ t, PrepPlan.Move e h a s t ∧ op.Retired h r a s t := by
  letI := bindings e h s.pci s.index
  intro armed code vmx
  let x := raiseCpuSignal a s.cpu
  have same : x.RIP = s.cpu.RIP ∧ x.RFLAGS = s.cpu.RFLAGS := by
    dsimp only [x]
    rcases a with _ | (_ | _) <;> exact ⟨rfl,rfl⟩
  have here := same.1.trans pc
  have setup : op.Args x.GPR := by unfold x; rw [raised_regs]; exact args
  have running := active pc
  cases op with
  | input =>
    obtain ⟨u,step,book,fixed,ip,regs,flags,ram,trace⟩ :=
      PortCodec.inl e h s.pci s.index x 0xcfc here setup armed code vmx
    have io : transaction h s.pci [⟨0xcfc,4,s.pci.read h⟩] [] = some r :=
      (read _ ok.1).trans (congrArg some ok.2.symm)
    refine ⟨_,PortCodec.moveRead running step trace io,ip,rfl,?_,flags.trans same.2,
      ram.trans (raised_ram a s.cpu),fixed,_,_,book⟩
    exact regs.trans (congrArg (fun v : Regs => Vector.set v 0
      ((s.pci.read h).toBitVec.setWidth 64)) (raised_regs a s.cpu))
  | output port value =>
    obtain ⟨u,step,book,fixed,ip,regs,flags,ram,trace⟩ :=
      PortCodec.outl e h s.pci s.index x port value here setup.1 setup.2 armed code vmx
    exact ⟨_,PortCodec.moveWrite running step trace ok,ip,rfl,regs.trans (raised_regs a s.cpu),
      flags.trans same.2,ram.trans (raised_ram a s.cpu),fixed,_,_,book⟩
  | enable =>
    obtain ⟨u,step,book,fixed,ip,regs,flags,ram,trace⟩ :=
      PortCodec.outw e h s.pci s.index x 0xcfc 6 here setup.1 setup.2 armed code vmx
    have io : transaction h s.pci [] [⟨0xcfc,2,6⟩] = some r := by
      rw [ok.1,ok.2]
      exact PrepPci.enable
    exact ⟨_,PortCodec.moveWrite running step trace io,ip,rfl,regs.trans (raised_regs a s.cpu),
      flags.trans same.2,ram.trans (raised_ram a s.cpu),fixed,_,_,book⟩

end Port
end Kernel.Proofs.Direct.PrepPci
