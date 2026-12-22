import Harness.Proofs.ProcessToolsCertified
import Harness.Proofs.ProcessToolsMov
import Harness.Proofs.ProcessSlotRegMove

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools.Certified
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Guarantees Kernel.Spec.Execution
open JobChannel.Startup JobChannel.Broker.Linked.Binary
open ToolsShared ToolsTrace Harness.Spec.Runtime
open Harness.Proofs.ProcessSlotTransport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def registerMove : ToolsTrace.Move → Bool
  | .load _ _ => false
  | .store _ _ => false
  | _ => true

theorem registerMove_bytes : ∀ (op : ToolsTrace.Move), registerMove op = true → op.Valid →
    RegMove.Bytes op.bytes
  | .reg64 dst src, _, _ => by
    obtain ⟨rex, modrm, eq, hrex, hmod, _, _⟩ := encodeMovR64R64_spec dst src
    show RegMove.Bytes (encodeMovR64R64 dst src)
    rw [eq]
    exact .mov_r64_r64 rex modrm hrex hmod
  | .reg32 dst src, _, _ => by
    show RegMove.Bytes (encodeMovR32R32 dst src)
    rcases encodeMovR32R32_spec dst src with ⟨modrm, eq, hmod, _, _⟩ | ⟨rex, modrm, eq, hrex, hmod, _, _⟩
    · rw [eq]
      exact .mov_r32_r32 modrm hmod
    · rw [eq]
      exact .mov_r32_r32_rex rex modrm hrex hmod
  | .literal dst value, _, _ => by
    obtain ⟨rex, code, eq, hrex, hop, _⟩ := encodeMovR64Imm64_spec dst value
    show RegMove.Bytes (encodeMovR64Imm64 dst value)
    rw [eq]
    exact .mov_r64_imm64 rex code hrex hop value
  | .signed dst value, _, _ => by
    obtain ⟨rex, modrm, eq, hrex, hmod, hreg, _⟩ := encodeMovR64Imm32_spec dst value
    show RegMove.Bytes (encodeMovR64Imm32 dst value)
    rw [eq]
    exact .mov_r64_imm32 rex modrm hrex hmod hreg value
  | .imm32 dst value, _, _ => by
    show RegMove.Bytes (encodeMovR32Imm32 dst value)
    rcases encodeMovR32Imm32_spec dst value with ⟨code, eq, hop, _⟩ | ⟨rex, code, eq, hrex, hop, _⟩
    · rw [eq]
      exact .mov_r32_imm32 code hop value
    · rw [eq]
      exact .mov_r32_imm32_rex rex code hrex hop value
  | .lea dst am, _, valid => by
    obtain ⟨hrex, _, hx, hb⟩ := am.rexByte_true_spec dst
    show RegMove.Bytes (encodeLeaR64M dst am)
    exact .lea_r64 (am.rexByte true dst) hrex (regLow dst) am valid hx hb
  | .load _ _, h, _ => by simp [registerMove] at h
  | .store _ _, h, _ => by simp [registerMove] at h

theorem registerSite_bytes {i : Nat} {op : ToolsTrace.Move} (site : ToolsTrace.MoveSite i op)
    (reg : registerMove op = true) : RegMove.Bytes (rawAt i) := by
  rw [site.raw]
  exact registerMove_bytes op reg site.valid

theorem CertAt.move {i : Nat} {op : ToolsTrace.Move} (site : ToolsTrace.MoveSite i op)
    (reg : registerMove op = true) : CertAt i :=
  CertAt.of (forms := RegMove.form) RegMove.replay fun _ _ _ _ =>
    ⟨_, ⟨registerSite_bytes site reg, rfl⟩, site.keep⟩

def registerMoves : List (Nat × ToolsTrace.Move) :=
  ToolsTrace.imm32Sites ++ (ToolsTrace.leaSites ++ (ToolsTrace.literalSites ++
    (ToolsTrace.reg32Sites ++ (ToolsTrace.reg64Sites ++ ToolsTrace.signedSites))))

theorem registerMoves_site {i : Nat} {op : ToolsTrace.Move} (h : (i, op) ∈ registerMoves) :
    ToolsTrace.MoveSite i op := by
  unfold registerMoves at h
  rcases List.mem_append.mp h with h | h
  · exact ToolsTrace.imm32_site h
  rcases List.mem_append.mp h with h | h
  · exact ToolsTrace.lea_site h
  rcases List.mem_append.mp h with h | h
  · exact ToolsTrace.literal_site h
  rcases List.mem_append.mp h with h | h
  · exact ToolsTrace.reg32_site h
  rcases List.mem_append.mp h with h | h
  · exact ToolsTrace.reg64_site h
  · exact ToolsTrace.signed_site h

theorem registerMoves_register : registerMoves.all (fun x => registerMove x.2) = true := by
  kernel_rfl

theorem registerMoves_cert {i : Nat} {op : ToolsTrace.Move} (h : (i, op) ∈ registerMoves) :
    CertAt i :=
  CertAt.move (registerMoves_site h) (List.all_eq_true.mp registerMoves_register (i, op) h)

def registerOffsets : List Nat := registerMoves.map Prod.fst

theorem registerOffsets_cert {i : Nat} (h : i ∈ registerOffsets) : CertAt i := by
  unfold registerOffsets at h
  obtain ⟨⟨j, op⟩, mem, eq⟩ := List.mem_map.mp h
  subst eq
  exact registerMoves_cert mem

end JobChannel.HTTPS.Agent.ProcessTools.Certified
