import Harness.Proofs.ProcessSlotMulFormReg
import Harness.Proofs.ProcessTransportBufferSpec
import Harness.Proofs.ProcessTransportBufferRegs
import Harness.Proofs.ProcessTransportBufferMemory
import Harness.Proofs.ProcessTransportBufferControl

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.BufferPC
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open _root_.Harness.Proofs.ProcessSlotTransport
open JobChannel.Startup JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k t : Nat}

theorem at22c (mul : MulR64Step) (p : Horizon r k t) : ExecutesSite r t 0x22c := by
  intro j s u bytes h
  have pin : Slice image 0x22c [0x49, 0xF7, 0xE1] :=
    Ops.pinned22c (σ := Slot.Mem) (by decide)
  have eq := h.bytes pin
  subst bytes
  have out := mul (guest := JobChannel.Broker.Linked.Binary.Slot3.profile)
    (sig := r.signals) (j := j) (p := 0) (s := s) (t := u)
    0x49 0xe1 (by decide) (by decide) (by decide)
    (bootPin r) (p.cov.mono h.lt) h.before.user h.user h.event h.before.clear
    h.before.mapped h.ready h.before.agree h.code h.step
  exact SiteOutput.ofAfter out ((FlagSet.empty _).project (by decide))

structure Forms : Prop where
  alu : RegAluSteps
  move : RegMove.Transport
  logic : RegLogicSteps
  condition : CondStep
  mul : MulR64Step
  loads : LoadForms
  stores : StoreSteps
  store64 : MovStoreStep
  addMem : ReadAlu.AddR64M64
  cmpMem : ReadAlu.CmpM8Imm8
  stack : StackStep
  jump : JccRel8Step
  tailJump : JmpRel32Step
  call : CallRelStep
  ret : RetStep

theorem put (f : Forms) (p : Horizon r k t) : SiteRange r t 0x190 0x1e8 :=
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x194) (at190 p) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x198) (at194 p) (by decide +kernel))
    (SiteRange.one (b := 0x19c) (at198 f.move p) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x19f) (at19c f.move p) (by decide +kernel))
    (SiteRange.one (b := 0x1a2) (at19f f.logic p) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x1a5) (at1a2 f.alu p) (by decide +kernel))
    (SiteRange.one (b := 0x1a7) (at1a5 f.logic p) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x1aa) (at1a7 f.alu p) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x1ae) (at1aa f.condition p) (by decide +kernel))
    (SiteRange.one (b := 0x1b1) (at1ae f.alu p) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x1b3) (at1b1 f.jump p) (by decide +kernel))
    (SiteRange.one (b := 0x1ba) (at1b3 f.stores p) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x1bd) (at1ba f.move p) (by decide +kernel))
    (SiteRange.one (b := 0x1c0) (at1bd f.logic p) (by decide +kernel))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x1c2) (at1c0 f.jump p) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x1c3) (at1c2 f.stack p) (by decide +kernel))
    (SiteRange.one (b := 0x1c6) (at1c3 f.move p) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x1c9) (at1c6 f.addMem p) (by decide +kernel))
    (SiteRange.one (b := 0x1cb) (at1c9 f.logic p) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x1cf) (at1cb f.loads p) (by decide +kernel))
    (SiteRange.one (b := 0x1d3) (at1cf f.stores p) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x1d6) (at1d3 f.alu p) (by decide +kernel))
    (SiteRange.one (b := 0x1d9) (at1d6 f.alu p) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x1db) (at1d9 f.jump p) (by decide +kernel))
    (SiteRange.one (b := 0x1df) (at1db p) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x1e0) (at1df f.stack p) (by decide +kernel))
    (SiteRange.one (b := 0x1e3) (at1e0 f.alu p) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x1e7) (at1e3 f.store64 p) (by decide +kernel))
    (SiteRange.one (b := 0x1e8) (at1e7 f.ret p) (by decide +kernel)))))))

theorem str (f : Forms) (p : Horizon r k t) : SiteRange r t 0x1e8 0x204 :=
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x1e9) (at1e8 f.stack p) (by decide +kernel))
    (SiteRange.one (b := 0x1ec) (at1e9 f.move p) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x1f3) (at1ec f.move p) (by decide +kernel))
    (SiteRange.one (b := 0x1f8) (at1f3 f.cmpMem p) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x1fc) (at1f8 f.move p) (by decide +kernel))
    (SiteRange.one (b := 0x1fe) (at1fc f.jump p) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x1ff) (at1fe f.stack p) (by decide +kernel))
    (SiteRange.one (b := 0x204) (at1ff f.tailJump p) (by decide +kernel)))))

theorem udec (f : Forms) (p : Horizon r k t) : SiteRange r t 0x204 0x268 :=
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x205) (at204 f.stack p) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x208) (at205 f.move p) (by decide +kernel))
    (SiteRange.one (b := 0x20c) (at208 f.alu p) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x20f) (at20c f.move p) (by decide +kernel))
    (SiteRange.one (b := 0x213) (at20f f.move p) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x215) (at213 f.logic p) (by decide +kernel))
    (SiteRange.one (b := 0x21f) (at215 f.move p) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x229) (at21f f.move p) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x22c) (at229 f.move p) (by decide +kernel))
    (SiteRange.one (b := 0x22f) (at22c f.mul p) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x232) (at22f f.alu p) (by decide +kernel))
    (SiteRange.one (b := 0x236) (at232 f.logic p) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x239) (at236 f.move p) (by decide +kernel))
    (SiteRange.one (b := 0x23c) (at239 f.move p) (by decide +kernel))))))
    (SiteRange.join (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x23f) (at23c f.move p) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x242) (at23f f.alu p) (by decide +kernel))
    (SiteRange.one (b := 0x246) (at242 f.logic p) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x24a) (at246 f.stores p) (by decide +kernel))
    (SiteRange.one (b := 0x24d) (at24a f.alu p) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x251) (at24d f.alu p) (by decide +kernel))
    (SiteRange.one (b := 0x254) (at251 f.move p) (by decide +kernel)))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x256) (at254 f.jump p) (by decide +kernel))
    (SiteRange.join (SiteRange.one (b := 0x25a) (at256 f.logic p) (by decide +kernel))
    (SiteRange.one (b := 0x25d) (at25a f.move p) (by decide +kernel))))
    (SiteRange.join (SiteRange.join (SiteRange.one (b := 0x262) (at25d f.call p) (by decide +kernel))
    (SiteRange.one (b := 0x266) (at262 f.alu p) (by decide +kernel)))
    (SiteRange.join (SiteRange.one (b := 0x267) (at266 f.stack p) (by decide +kernel))
    (SiteRange.one (b := 0x268) (at267 f.ret p) (by decide +kernel)))))))

theorem ofForms (f : Forms) : BufferSites := by
  intro r k t p _
  exact ((put f p).join (str f p)).join (udec f p)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.BufferPC
