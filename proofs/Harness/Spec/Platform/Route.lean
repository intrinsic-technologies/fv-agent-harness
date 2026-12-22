import Harness.Spec.KernelRun

/-! The trusted service is responsible for checking the HTTPS peer. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Layout
open Harness.Spec.Runtime Kernel.Spec.Guarantees.Definitions Kernel.Spec.PacketFilter
open Kernel.Spec.Execution Kernel.Spec.Statement Kernel.Spec.Guarantees

variable [deployment : Harness.Spec.Deployment]
structure Kernel : Prop where
  egress : EgressGuarantee large deployment.destination KernelLinkMap.pinned.adoptedMacAddr
  confinement : ConfinementGuarantee large deployment.destination
  ingress : IngressGuarantee large

def Quiet (o : StepObs) := o.portReads = [] ∧ o.portWrites = [] ∧ o.mmioWrites = []

structure NetworkStep (r : KernelRun) (n : Nat) : Prop where
  filtered : EmittedFramesAllowed r.world.netCfg (r.obs n)
  address : ∀ frame ∈ (r.obs n).txFrames,
    macMatchesAt frame 0 deployment.destination.router = true ∧
    macMatchesAt frame 6 r.world.deviceMac = true ∧
    loadBe32 frame 26 = deployment.destination.localIp ∧ loadBe32 frame 30 = deployment.destination.peerIp ∧
    byteAt frame 23 = 6 ∧ loadBe16 frame 36 = deployment.destination.peerPort
  ports : (r.obs n).portReads = [] ∧ (r.obs n).portWrites = []
  user : (r.state n).cpu.CPL = 3 → Quiet (r.obs n)
  distinct : ∀ i, large.layout.activeSlotOfCR3 (r.state n).cpu.CR3 = some i →
    i.val ≠ 0 → Quiet (r.obs n)
  uart : ∀ j ≤ n, (r.state j).cpu.CPL = 3 → (r.obs n).uartWrites = []
  authority : Tx.authority KernelLinkMap.pinned large r.world r.state r.obs n r.Covered

variable {r : KernelRun} {n : Nat}

theorem Kernel.step (proof : Kernel) (r : KernelRun) (n : Nat) (covered : r.Covered (n+1)) :
    NetworkStep r n := by
  have egress := proof.egress.egress
  obtain ⟨allowed,io,user,other⟩ :=
    egress.networkEgress _ _ r.signals _ r.boot n covered
  have authority := egress.transmitAuthority _ _ r.signals _ r.boot n covered
  refine ⟨?_,?_,io,user,other,?_,authority⟩
  · rw [r.boot.1.2.2.1]
    exact allowed
  · intro f mem
    obtain ⟨_,_,gateway,mac,_,_,_,_,_,tcp,localIp,remoteIp,_,_,_,port,_⟩ :=
      allowedEgressFrame_spec (allowed f mem)
    exact ⟨gateway,mac,localIp,remoteIp,tcp,port⟩
  · intro j le before
    have console := proof.egress.bootConsole.2 _ _ _ r.boot r.signals n
      (covered.mono (Nat.le_succ _))
    exact Classical.byContradiction fun output => (console.1 covered output).2 j le before

structure Sent (r : KernelRun) (n j id : Nat) (f : ByteArray) : Prop where
  atOrBefore : j ≤ n
  publish : Tx.publication KernelLinkMap.pinned large r.world r.state r.obs j (Tx.emittedCount r.obs n) id f
  packet : (r.obs n).txFrames = [f]
  resident : ∀ t, j ≤ t → t ≤ n → ∀ i : Fin f.size, PhysicalMemory.read (r.state t).cpu.external
    (Tx.bufferAddr id + BitVec.ofNat 64 i.val) = some f[i.val]
  late : (r.state n).cpu.CPL = 3 → Tx.owed KernelLinkMap.pinned r.state r.obs j n (Tx.emittedCount r.obs n)

theorem NetworkStep.sent (step : NetworkStep r n) (out : (r.obs n).txFrames ≠ []) :
    ∃ j id f, Sent r n j id f := by
  obtain ⟨j,p,id,f,le,pub,rfl,frame,resident,late⟩ := step.authority.2 out
  exact ⟨j,id,f,le,pub,frame,resident,late⟩

end JobChannel.HTTPS.Agent
