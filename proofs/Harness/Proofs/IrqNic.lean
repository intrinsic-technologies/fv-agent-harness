import Harness.Proofs.IrqVm
import Harness.Proofs.TxBudget
import Harness.Proofs.EthFilter
import Harness.Proofs.EthIngress
import Harness.Proofs.NicSysAdapters
import Harness.Proofs.NicAdminBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 120000000

namespace JobChannel.HTTPS.Agent.Low

derive_irq tx_budget_charge, tx_budget_charge_accept, tx_budget_charge_reject,
  eth_filter_check, eth_ingress_check

derive_irq NicSys.nic_rx_ready, NicSys.nic_tx_space, NicSys.post_rx_procedure,
  NicSys.post_rx, NicSys.txPublish, NicSys.sys_net_tx, NicSys.sysNetTx_preserves_confinement,
  NicSys.sys_net_rx, NicSys.sysNetRx_preserves_confinement, NicSys.Confinement.pipeRecords,
  NicSys.Confinement.waits_iff, NicSys.changedStore_excludes_waits, NicSys.txBeforeSubmit

derive_irq NicDone.complete_tx, NicDone.completeTx_preserves_confinement, NicDone.Outcome.noReuse,
  NicDone.Outcome.onMetal, NicDone.Outcome.buffers, NicDone.Outcome.tail,
  NicAdmin.shutdownAdmin, NicAdmin.destroy_tx, NicAdmin.stop_device_fault, NicAdmin.complete_tx,
  NicAdmin.completeTxCb, NicAdmin.sys_net_tx

end JobChannel.HTTPS.Agent.Low
